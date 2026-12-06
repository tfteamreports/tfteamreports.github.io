"""
Toolforce competitor price undercut checker.

1. Reads toolforce.ie's best sellers and live prices straight from the
   public storefront (no API key needed). Optional: BigCommerce API keys
   or a products.csv instead.
2. Looks each product up on every competitor by part number / MPN / EAN.
3. Writes docs/data/latest.json (read by the dashboard) and a dated
   snapshot in docs/data/history/.

On GitHub Actions the list is split across parallel jobs:
  run.py --shard 0/2 --part part-0.json   (and 1/2)  check one share each
  run.py --merge part-0.json part-1.json            write the outputs above
  Rolling: config rolling_every N checks most products at rivals one run in N (top rolling_always_top every run); ROLLING_EVERY=1 forces a full check.
Plain `run.py` still checks everything in one go.

No AI, no paid services. Runs on GitHub Actions for free.
"""
from __future__ import annotations
from concurrent.futures import ThreadPoolExecutor

import csv
import datetime as dt
import html
import json
import os
import re
import sys
import random
import threading
import time
from zoneinfo import ZoneInfo
import zlib
from pathlib import Path
from urllib.parse import quote_plus, urljoin

import requests
import yaml
from bs4 import BeautifulSoup

ROOT = Path(__file__).resolve().parent.parent
DATA = ROOT / "docs" / "data"
HIST = DATA / "history"
CFG = yaml.safe_load((ROOT / "config.yaml").read_text())

UA = ("Mozilla/5.0 (compatible; ToolforcePriceCheck/1.0; "
      "+https://toolforce.ie)")
S = requests.Session()
S.headers.update({"User-Agent": UA, "Accept-Language": "en-IE,en;q=0.9"})

VAT = float(CFG.get("vat_rate", 0.23))
DELAY = float(CFG.get("request_delay_seconds", 1.5))


# ---------------------------------------------------------------- helpers
def norm(code: str | None) -> str:
    return re.sub(r"[^A-Z0-9]", "", (code or "").upper())


def tokens(text: str) -> set[str]:
    """Split a title into normalised code-like tokens."""
    parts = re.split(r"[\s,/()|]+", text or "")
    out = {norm(p) for p in parts if p}
    return {t for t in out if len(t) >= 4}


def clean_title(text: str | None) -> str | None:
    """Decode HTML entities in a rival's title ("1/2&#8243;" -> 1/2″, "&amp;" -> &), twice for
    double-encoded ones ("&amp;#8243;"). Applied in _row() to every stored rival listing (all adapters,
    rolling/blocked carries and the committed-data merge); matching still runs on the adapter's raw title."""
    if not isinstance(text, str) or "&" not in text:
        return text
    return html.unescape(html.unescape(text))


def money(text: str | None) -> float | None:
    if text is None:
        return None
    m = re.search(r"(\d[\d,]*\.?\d*)", str(text))
    return float(m.group(1).replace(",", "")) if m else None


HEALTH: dict[str, list[int]] = {}  # host -> [requests, errors]


def _host(url: str) -> str:
    from urllib.parse import urlparse
    return urlparse(url).netloc.lower().removeprefix("www.")


HOST_DELAY: dict[str, float] = {}  # grows when a site starts refusing us
HOST_FAILS: dict[str, int] = {}     # consecutive failed calls per site
DEAD_AFTER = 4                      # after this many failures in a row, skip the site for the rest of the run
# per-site minimum gap between requests (config: request_delay on a competitor), for sites that block bursts
HOST_MIN: dict[str, float] = {
    _host(c["base_url"]): float(c["request_delay"])
    for c in CFG.get("competitors", []) if c.get("request_delay") and c.get("base_url")
}
# per-site read timeout (config: timeout on a competitor) for slow-but-answering sites; default 12 s
HTTP_TIMEOUT = 12
HOST_TIMEOUT: dict[str, float] = {
    _host(c["base_url"]): float(c["timeout"])
    for c in CFG.get("competitors", []) if c.get("timeout") and c.get("base_url")
}


# Bot checks: some sites (Caulfield, 3 Dec) intermittently answer GitHub's servers with an empty
# "checking you're not a bot" page (HTTP 202, no body) instead of the product. Such a read is
# "blocked", not "not listed": the rival's last good price is carried (check_products) and the
# miss isn't counted as a lost match. _TL.blocked is set per rival lookup (one thread per rival).
_TL = threading.local()
BLOCKED: dict[str, int] = {}   # host -> blocked answers this run
BOT_MARKS = ("not a bot", "just a moment", "verify you are human", "are you a robot", "challenge-platform",
             "awswaf", "aws-waf-token", "cf-chl", "_incapsula_", "please enable javascript and cookies")


class Blocked(requests.RequestException):
    """The site answered with a bot check / refusal instead of the page."""


def bot_page(r) -> bool:
    if r.status_code in (202, 401, 403, 429) and len(r.content) < 5000:
        return True  # empty 202 = JS challenge (Caulfield); short 401/403/429 = refusal
    if r.headers.get("x-amzn-waf-action") or r.headers.get("cf-mitigated"):
        return True
    if len(r.content) < 20000:
        t = r.text[:20000].lower()
        return any(m in t for m in BOT_MARKS)
    return False


def _mark_blocked(host: str, r=None) -> None:
    _TL.blocked = True
    BLOCKED[host] = BLOCKED.get(host, 0) + 1
    if r is not None and BLOCKED[host] <= 3:  # a few samples per run for the logs
        hd = {k: v for k, v in r.headers.items() if k.lower() in ("server", "content-type", "x-amzn-waf-action",
              "cf-mitigated", "via", "x-cache", "retry-after")}
        print(f"  !! bot check from {host}: HTTP {r.status_code}, {len(r.content)} bytes, {r.url} {hd}")


# Transient errors (4 Dec 2026): a short network blip on one runner (run 47316499594, shard 2, ~3 min) timed out
# 9 rival hosts at once; Munster Auto and McQuillan Tools hit DEAD_AFTER and were skipped for the rest of the shard,
# and every skipped lookup was taken as "not listed" (58/59 errors, 13 false lost matches, real prices dropped).
# Now: (1) after get()'s usual 2 attempts, a transient failure (timeout, connection reset, 5xx, empty body) gets
# up to 2 polite extra tries per call, after 3 s then 8 s, capped per host and per run; (2) a host's delay grows
# while its errors cluster and eases back after a run of clean answers; (3) a host marked dead by plain errors
# (not by a bot check) is probed once more after a 2, then 5, then 10 min cool-down (at most 3 probes a run); (4) every
# failed lookup sets _TL.error, so check_products carries the rival's last price instead of dropping it.
TRANSIENT_STATUS = (500, 502, 503, 504, 520, 521, 522, 523, 524)
RETRY_WAITS = (3, 8)                 # seconds before the extra tries of one call
RETRY_HOST_CAP = 3                   # calls per host per run that may use the extra tries
RETRY_RUN_CAP = 12                   # ... and per run (shard) in total
RETRY_STOP_AFTER = 35 * 60           # no extra tries once the shard has run this long (job cap 50 min)
REVIVE_AFTER = (120, 300, 600)          # cool-downs before probing a host that went dead on plain errors
RETRIES: dict[str, int] = {}         # host -> calls that used the extra tries
RETRY_SAVED: dict[str, int] = {}     # host -> calls rescued by an extra try
ERR_KINDS: dict[str, dict[str, int]] = {}  # host -> error kind -> count (logged per run)
DEAD_UNTIL: dict[str, float] = {}    # host -> time it may be probed again
REVIVED: dict[str, int] = {}         # host -> probes used
HOST_OK: dict[str, int] = {}         # consecutive good answers (delay eases back)
T_START = time.time()
NO_RETRY_HOSTS = ("toolforce.ie",)   # own site: its own fallback logic (TF_PAGE_GAP, search blocked)


class Transient(requests.RequestException):
    """A failure worth another try later: timeout, connection reset, 5xx, empty body."""


def _kind(e) -> str:
    if isinstance(e, requests.Timeout):
        return "timeout"
    if isinstance(e, requests.ConnectionError):
        return "connection"
    if isinstance(e, requests.HTTPError) and e.response is not None:
        return f"HTTP {e.response.status_code}"
    return type(e).__name__


def _note_err(host: str, kind: str) -> None:
    ERR_KINDS.setdefault(host, {})
    ERR_KINDS[host][kind] = ERR_KINDS[host].get(kind, 0) + 1


def _fail_lookup() -> None:
    _TL.error = True  # this rival lookup failed: its last price is carried, never taken as "not listed"


def _lookup_error(comp: dict, e: Exception) -> None:
    """An adapter's search or page read failed (network, bot check, unreadable JSON/HTML): print it and mark the
    lookup as an error. A 404 is an answer (the page is gone), not an error."""
    print(f"  {comp['name']}: {e}")
    if not (isinstance(e, requests.HTTPError) and e.response is not None and e.response.status_code == 404):
        _fail_lookup()


def _once(host: str, method: str, url: str, kw: dict, attempts: int = 2):
    """The original two attempts (12 s timeout, or the site's own config timeout; short pauses). Returns the response, or raises Blocked,
    a 404 HTTPError (an answer), Transient, or RequestException (other failure)."""
    last = None
    for attempt in range(attempts):
        time.sleep(max(HOST_DELAY.get(host, DELAY), HOST_MIN.get(host, 0)) * random.uniform(1.0, 1.3))  # jitter: no fixed rhythm
        try:
            r = S.request(method, url, timeout=HOST_TIMEOUT.get(host, HTTP_TIMEOUT), **kw)
            if r.status_code != 404 and bot_page(r):
                if attempt < attempts - 1:
                    time.sleep(6)  # one gentle retry, then give up on this lookup
                    continue
                _mark_blocked(host, r)
                _note_err(host, f"bot check {r.status_code}")
                raise Blocked(f"{host}: bot check (HTTP {r.status_code}, {len(r.content)} bytes)")
            if r.status_code in (403, 429, 500, 502, 503) and attempt < attempts - 1:
                HOST_DELAY[host] = min(HOST_DELAY.get(host, DELAY) * 2, 4.0)  # slow down for this site
                time.sleep(3)
                continue
            r.raise_for_status()
            if r.status_code == 200 and not r.content:
                raise Transient(f"{host}: empty answer")
            return r
        except Blocked:
            raise
        except requests.HTTPError as e:
            if e.response is not None and e.response.status_code == 404:
                raise  # a missing page is an answer, not a slow site
            last = e
            if attempt < attempts - 1:
                time.sleep(2)
                continue
            if e.response is not None and e.response.status_code in (403, 429):
                _mark_blocked(host)  # refused (rate limit / firewall): same as a bot check for carrying prices
        except requests.RequestException as e:
            last = e
            if attempt < attempts - 1:
                time.sleep(2)
                continue
    kind = _kind(last) if last is not None else "unknown"
    _note_err(host, kind)
    transient = isinstance(last, (requests.Timeout, requests.ConnectionError, requests.exceptions.ChunkedEncodingError,
                                  Transient)) or (isinstance(last, requests.HTTPError) and last.response is not None
                                                  and last.response.status_code in TRANSIENT_STATUS)
    raise (Transient if transient else requests.RequestException)(f"{host} not answering ({kind})")


def _dead_note(host: str) -> None:
    if HOST_FAILS[host] == DEAD_AFTER:
        n = REVIVED.get(host, 0)
        if not BLOCKED.get(host) and host not in NO_RETRY_HOSTS and n < len(REVIVE_AFTER):
            DEAD_UNTIL[host] = time.time() + REVIVE_AFTER[n]
            print(f"  !! {host} failed {DEAD_AFTER} times in a row, pausing it for {REVIVE_AFTER[n]}s "
                  f"(lookups meanwhile carry last prices)")
        else:
            DEAD_UNTIL[host] = float("inf")
            print(f"  !! {host} failed {DEAD_AFTER} times in a row, skipping it for the rest of this run")


def get(url: str, method: str = "GET", **kw):
    host = _host(url)
    h = HEALTH.setdefault(host, [0, 0])
    h[0] += 1
    if getattr(_TL, "blocked", False) and BLOCKED.get(host):
        h[1] += 1  # this lookup already hit the bot check: don't keep knocking, its last price is carried
        _fail_lookup()
        raise Blocked(f"{host}: bot check earlier in this lookup, not retrying")
    probe = False
    if HOST_FAILS.get(host, 0) >= DEAD_AFTER:
        if time.time() < DEAD_UNTIL.get(host, float("inf")):
            h[1] += 1
            if BLOCKED.get(host):
                _TL.blocked = True
            _fail_lookup()
            raise requests.RequestException(f"{host} skipped: not answering this run")
        probe = True  # cool-down over: one probe call (no extra tries); a failure pauses it again
        REVIVED[host] = REVIVED.get(host, 0) + 1
        DEAD_UNTIL[host] = float("inf")  # other threads wait for this probe's verdict
        print(f"  {host}: probing again after the pause ({REVIVED[host]}/{len(REVIVE_AFTER)})")
    tries = 0
    while True:
        try:
            r = _once(host, method, url, kw, 1 if tries else 2)  # an extra try is one attempt
            HOST_FAILS[host] = 0
            if tries:
                RETRY_SAVED[host] = RETRY_SAVED.get(host, 0) + 1
            HOST_OK[host] = HOST_OK.get(host, 0) + 1
            if HOST_OK[host] >= 10 and HOST_DELAY.get(host, 0) > max(DELAY, HOST_MIN.get(host, 0)) and host in RAISED:
                HOST_DELAY[host] = max(DELAY, HOST_DELAY[host] * 0.75)  # errors stopped clustering: ease back
                HOST_OK[host] = 0
            if probe:
                print(f"  {host}: answering again")
            return r
        except requests.HTTPError as e:
            if e.response is not None and e.response.status_code == 404:
                HOST_FAILS[host] = 0
                raise
            err = e
        except Blocked as e:
            err = e
        except Transient as e:
            err = e
            HOST_OK[host] = 0
            # errors clustering at this host: widen its gap (max 4 s, eases back after 10 clean answers)
            HOST_DELAY[host] = min(max(HOST_DELAY.get(host, DELAY), DELAY) * 1.5, 4.0)
            RAISED.add(host)
            if (not probe and tries < len(RETRY_WAITS) and host not in NO_RETRY_HOSTS
                    and (tries or (RETRIES.get(host, 0) < RETRY_HOST_CAP and sum(RETRIES.values()) < RETRY_RUN_CAP
                                   and time.time() - T_START < RETRY_STOP_AFTER))):
                if not tries:
                    RETRIES[host] = RETRIES.get(host, 0) + 1
                print(f"  {host}: {e}; trying again in {RETRY_WAITS[tries]}s")
                time.sleep(RETRY_WAITS[tries])
                tries += 1
                continue
        except requests.RequestException as e:
            err = e
        h[1] += 1
        HOST_FAILS[host] = DEAD_AFTER if probe else HOST_FAILS.get(host, 0) + 1
        _dead_note(host)
        _fail_lookup()
        raise err


RAISED: set[str] = set()  # hosts whose delay was raised by transient errors this run


def inc_vat(price: float | None, includes: bool) -> float | None:
    if price is None:
        return None
    return round(price if includes else price * (1 + VAT), 2)


# ------------------------------------------------------- toolforce products
def toolforce_products() -> list[dict]:
    store = os.getenv("BC_STORE_HASH")
    token = os.getenv("BC_ACCESS_TOKEN")
    if store and token:
        return bigcommerce_top_sellers(store, token)
    src = CFG["toolforce"].get("source", "storefront")
    if src == "storefront":
        return storefront_top_sellers()
    csv_path = ROOT / "products.csv"
    if csv_path.exists():
        print("Reading products.csv")
        return csv_products(csv_path)
    sys.exit("No product source: set toolforce.source to storefront in config.yaml")


CODE_RE = re.compile(r"^(?=.*\d)[A-Z0-9][A-Z0-9.\-/]{4,}$", re.I)
UNIT_RE = re.compile(r"^\d+(\.\d+)?(MM|CM|M|AH|V|W|KG|L|ML|PC|PCS|PK)$", re.I)


def name_codes(name: str) -> list[str]:
    """Part-number-looking words in a product title, e.g. M18FSAG-0, 4932471358."""
    out = []
    for w in re.split(r"[\s,()|]+", name or ""):
        w = w.strip(".-")
        if CODE_RE.match(w) and not UNIT_RE.match(w) and len(norm(w)) >= 5:
            out.append(w)
    return out


def code_variants(codes: list[str]) -> list[str]:
    """Other ways rivals write the same part: no spaces, no shop prefix
    (DRA82583 -> 82583, SIP05733 -> 05733), no region suffix (DCB549-XJ -> DCB549)."""
    out = []
    for c in codes:
        if not c:
            continue
        for v in (c, c.replace(" ", "")):
            out.append(v)
            v2 = re.sub(r"^(DRA|SIP)(?=\d{4,}$)", "", v, flags=re.I)
            out.append(v2)
            out.append(re.sub(r"-(XJ|GB|QW|GB1)$", "", v2, flags=re.I))
    # a usable code has a digit and isn't a spec like 10W40 (oil grade) - "FREEFLEX" or
    # "10W40" would match any brand's product with that word
    ok = lambda o: len(norm(o)) >= 4 and re.search(r"\d", o) and not re.fullmatch(r"\d{1,2}W-?\d{2}", o, re.I)
    return list(dict.fromkeys(o for o in out if ok(o)))


SEEN_RANK: dict[str, int] = {}  # every SKU's bestseller position seen while scanning, filters or not


class TFListBlocked(Exception):
    """toolforce.ie's own Cloudflare challenged search.php (seen 3 Dec 13:00 and 15:00 UTC on GitHub's runners)."""


def _tf_search(url: str):
    """get() for toolforce.ie search.php: a bot check / refusal (403, cf-mitigated: challenge) becomes
    TFListBlocked, so the run falls back to the last good best seller list + product pages."""
    host = _host(url)
    try:
        return get(url)
    except Blocked as e:
        _tf_unblock(host)
        raise TFListBlocked(str(e)) from e
    except requests.HTTPError:
        raise
    except requests.RequestException as e:
        if BLOCKED.get(host):  # final 403/429 refusal
            _tf_unblock(host)
            raise TFListBlocked(str(e)) from e
        raise


def _tf_unblock(host: str) -> None:
    """After a search.php challenge, product pages may still pass: clear the per-lookup block and the
    fail count so get() doesn't refuse them, but keep a slower pace for toolforce.ie (it 502s when hammered)."""
    _TL.blocked = False
    HOST_FAILS[host] = 0
    HOST_MIN[host] = max(HOST_MIN.get(host, 0), TF_PAGE_GAP)


def _storefront_items(url: str) -> list[dict]:
    """BigCommerce embeds the product list (sku, name, url, live price inc VAT) as JSON in the page."""
    html = _tf_search(url).text
    m = re.search(r'var BODL = JSON\.parse\("((?:[^"\\]|\\.)*)"\)', html)
    if not m:
        sys.exit("Could not read toolforce.ie product list (page layout changed?)")
    data = json.loads(json.loads('"' + m.group(1) + '"'))
    return (data.get("search") or {}).get("products") or data.get("products") or []


def tf_stock(p: dict):
    """Toolforce's own stock from the storefront JSON already read: stock_level 0 =
    'Out of Stock' on the product page, a number above 0 = in stock, null = stock
    not tracked (sellable) unless the product has options (stock sits on variants: unknown)."""
    lvl = p.get("stock_level")
    if lvl is None:
        return None if p.get("has_options") else True
    try:
        return float(lvl) > 0
    except (TypeError, ValueError):
        return None


def _product_row(p: dict, rank) -> dict:
    price = ((p.get("price") or {}).get("with_tax") or {}).get("value")
    sku = (p.get("sku") or "").strip()
    return {
        "name": p["name"].strip(),
        "brand": ((p.get("brand") or {}).get("name") or "").strip(),
        "rank": rank,
        "image": ((p.get("image") or {}).get("data") or "").replace("{:size}", "160x160"),
        "sku": sku,
        "codes": code_variants([sku, *name_codes(p["name"])]),
        "price": round(float(price), 2),
        "cost_ex_vat": None,
        "total_sold": None,
        "url": p.get("url", "").split("?")[0],
        "tf_in_stock": tf_stock(p),
    }


def pinned_products(have: list[dict], pins: list[str] | None = None) -> list[dict]:
    """config.yaml pinned_skus: always checked, whatever their bestseller rank,
    price or brand. Each is looked up by SKU in the toolforce.ie search.
    `pins` limits it to some of them (one shard's share)."""
    if pins is None:
        pins = [str(s).strip() for s in (CFG.get("pinned_skus") or []) if str(s).strip()]
    by_norm = {norm(p["sku"]): p for p in have}
    base = CFG["toolforce"]["base_url"].rstrip("/")
    out, missing, cached_pins = [], [], []
    for sku in pins:
        hit = by_norm.get(norm(sku))
        if hit:  # already a top seller: just mark it
            hit["pinned"] = True
            continue
        if TF_SEARCH_BLOCKED:
            cached_pins.append(sku)
            continue
        try:
            items = _storefront_items(f"{base}/search.php?search_query={quote_plus(sku)}&section=product&limit=100")
        except SystemExit:
            items = []
        except TFListBlocked as e:
            print(f"  !! toolforce.ie search.php challenged during pinned SKUs ({e}): "
                  f"the rest come from the last check + their product pages")
            _set_tf_blocked(list_cached=False)
            cached_pins.append(sku)
            continue
        p = next((i for i in items if norm(i.get("sku")) == norm(sku)
                  and ((i.get("price") or {}).get("with_tax") or {}).get("value") is not None), None)
        if not p:
            missing.append(sku)
            continue
        row = _product_row(p, SEEN_RANK.get(p["sku"].strip()))
        row["pinned"] = True
        by_norm[norm(sku)] = row
        out.append(row)
    if cached_pins:
        rows = cached_rows(cached_pins)
        out += rows
        print(f"  pinned SKUs from the last check: {len(rows)} of {len(cached_pins)}")
    print(f"Pinned SKUs: {len(pins)} listed, {len(out)} added beyond the best sellers"
          + (f", not found on toolforce.ie: {', '.join(missing)}" if missing else ""))
    return out


def storefront_top_sellers() -> list[dict]:
    """toolforce.ie search sorted by best selling; BigCommerce embeds the
    product list (sku, name, url, live price inc VAT) as JSON in the page."""
    n = int(CFG.get("top_sellers", 40))
    base = CFG["toolforce"]["base_url"].rstrip("/")
    query = CFG["toolforce"].get("storefront_query", "a")
    brands = {b.lower() for b in CFG["toolforce"].get("brands", [])}
    min_price = float(CFG["toolforce"].get("min_price_eur", 0))
    # config extra_top_sellers: best sellers of other brands, kept with their real rank, not counted toward n
    extra = {norm(s) for s in (CFG.get("extra_top_sellers") or [])}
    out, seen, page, rank, skipped = [], set(), 1, 0, 0
    tracked = lambda: sum(1 for o in out if not o.get("extra_top"))
    while tracked() < n and page <= 10:
        url = (f"{base}/search.php?search_query={quote_plus(query)}"
               f"&sort=bestselling&limit=100&section=product&page={page}")
        html = _tf_search(url).text
        m = re.search(r'var BODL = JSON\.parse\("((?:[^"\\]|\\.)*)"\)', html)
        if not m:
            sys.exit("Could not read toolforce.ie product list (page layout changed?)")
        data = json.loads(json.loads('"' + m.group(1) + '"'))
        items = (data.get("search") or {}).get("products") or data.get("products") or []
        if not items:
            break
        for p in items:
            rank += 1
            if p.get("sku"):
                SEEN_RANK.setdefault(p["sku"].strip(), rank)
            price = ((p.get("price") or {}).get("with_tax") or {}).get("value")
            if price is None:
                continue
            sku = (p.get("sku") or "").strip()
            brand = ((p.get("brand") or {}).get("name") or "").strip()
            # Only products worth watching: a brand other shops also stock,
            # a price where a gap matters, and one row per SKU.
            is_extra = norm(sku) in extra
            if ((brands and brand.lower() not in brands and not is_extra)
                    or (float(price) < min_price and not is_extra) or not sku or sku in seen):
                skipped += 1
                continue
            seen.add(sku)
            codes = code_variants([sku, *name_codes(p["name"])])
            img = ((p.get("image") or {}).get("data") or "").replace("{:size}", "160x160")
            out.append({
                "name": p["name"].strip(),
                "brand": brand,
                "rank": rank,
                "image": img,
                "sku": sku,
                "codes": codes,
                "price": round(float(price), 2),
                "cost_ex_vat": None,
                "total_sold": None,
                "url": p.get("url", "").split("?")[0],
                "tf_in_stock": tf_stock(p),
                **({"extra_top": True} if is_extra else {}),
            })
            if tracked() >= n:
                break
        page += 1
    got = {norm(o["sku"]) for o in out if o.get("extra_top")}
    print(f"Read {len(out)} best sellers from toolforce.ie (skipped {skipped} off-brand, cheap or duplicate; "
          f"{len(got)} of {len(extra)} extra_top_sellers" + (f", not in the scanned pages: {sorted(extra - got)}" if extra - got else "") + ")")
    return out


# ------------------------------------------ fallback: search.php challenged
# toolforce.ie's Cloudflare sometimes challenges GitHub's runners on search.php (HTTP 403, cf-mitigated:
# challenge) while product pages still pass. Then the run reuses the best seller list and ranks from the
# last latest.json (pinned SKUs too) and reads each product's live price + stock from its own page.
TF_PAGE_GAP = 3.0                  # seconds between toolforce.ie requests in fallback (4 shards in parallel)
TF_SEARCH_BLOCKED = False          # search.php challenged this run
TF_LIST_CACHED_SINCE: str | None = None  # when the reused best seller list was really read (UTC)
_PREV: dict | None = None


def _prev_latest() -> dict:
    global _PREV
    if _PREV is None:
        try:
            _PREV = json.loads((DATA / "latest.json").read_text())
        except Exception:  # noqa: BLE001
            _PREV = {}
    return _PREV


def _set_tf_blocked(list_cached: bool = True) -> None:
    """list_cached=False: only the pinned SKU lookups were challenged, the best seller list itself is fresh."""
    global TF_SEARCH_BLOCKED, TF_LIST_CACHED_SINCE
    TF_SEARCH_BLOCKED = True
    if not list_cached:
        return
    prev = _prev_latest()
    TF_LIST_CACHED_SINCE = prev.get("toolforce_list_cached_since_utc") or prev.get("updated_utc")


def _cached_product(r: dict) -> dict:
    """A previous latest.json row back in the shape storefront_top_sellers() returns."""
    return {
        "name": r["name"], "brand": r.get("brand") or "", "rank": r.get("rank"), "image": r.get("image") or "",
        "sku": r["sku"], "codes": code_variants([r["sku"], *name_codes(r["name"])]),
        "price": r["price"], "cost_ex_vat": None, "total_sold": r.get("total_sold"), "url": r.get("url") or "",
        "tf_in_stock": r.get("tf_in_stock"), "_prev_stock": r.get("tf_in_stock"),
    }


def cached_rows(skus: list[str]) -> list[dict]:
    """Previous rows for these SKUs (config order); a SKU never seen before can't be found without search."""
    by = {norm(r["sku"]): r for r in _prev_latest().get("products", [])}
    out = []
    for s in skus:
        r = by.get(norm(s))
        if r:
            p = _cached_product(r)
            p["pinned"] = True
            out.append(p)
    return out


def cached_top_sellers() -> list[dict]:
    """The best sellers of the last check, in their rank order (rows with a rank, pinned or not)."""
    rows = [r for r in _prev_latest().get("products", []) if r.get("rank")]
    if not rows:
        sys.exit("toolforce.ie search.php is challenged and there is no earlier best seller list to reuse")
    rows.sort(key=lambda r: r["rank"])
    print(f"Reusing {len(rows)} best sellers + ranks from the last check (list read {TF_LIST_CACHED_SINCE})")
    return [_cached_product(r) for r in rows]


def refresh_from_pages(products: list[dict]) -> list[dict]:
    """Live Toolforce price + stock from each product page (BODL productPriceWithTax, schema.org
    availability), one request every TF_PAGE_GAP s or more. A 404 drops the product (gone or moved);
    any other failure keeps the last price, flagged tf_price_cached. Too many failures: stop the run."""
    HOST_MIN[_host(CFG["toolforce"]["base_url"])] = max(HOST_MIN.get(_host(CFG["toolforce"]["base_url"]), 0), TF_PAGE_GAP)
    out, ok, kept, gone = [], 0, 0, 0
    for p in products:
        prev_stock = p.pop("_prev_stock", p.get("tf_in_stock"))
        if not p.get("url"):
            p["tf_price_cached"] = True
            kept += 1
            out.append(p)
            continue
        try:
            html = get(p["url"]).text
            _TL.blocked = False
            m = re.search(r'var BODL = JSON\.parse\("((?:[^"\\]|\\.)*)"\)', html)
            d = json.loads(json.loads('"' + m.group(1) + '"')) if m else {}
            price = d.get("productPriceWithTax")
            if price is None:
                raise ValueError("no productPriceWithTax on the page")
            p["price"] = round(float(price), 2)
            if d.get("productTitle"):
                p["name"] = d["productTitle"].strip()
            av = re.search(r'"availability"\s*:\s*"[^"]*/(\w+)"', html)
            av = av and av.group(1).lower()
            if av in ("outofstock", "soldout", "discontinued"):
                p["tf_in_stock"] = False
            elif av in ("instock", "limitedavailability", "preorder", "backorder", "onlineonly"):
                # options products: stock sits on variants, so keep "unknown" as the list read did
                p["tf_in_stock"] = None if prev_stock is None else True
            ok += 1
            out.append(p)
        except requests.HTTPError as e:
            _TL.blocked = False
            if e.response is not None and e.response.status_code == 404:
                gone += 1
                print(f"  {p['sku']}: product page gone (404), left out this run: {p['url']}")
                continue
            p["tf_price_cached"] = True
            kept += 1
            out.append(p)
        except Exception as e:  # noqa: BLE001
            _TL.blocked = False
            print(f"  {p['sku']}: product page not read ({e}), keeping last price {p['price']}")
            p["tf_price_cached"] = True
            kept += 1
            out.append(p)
    print(f"Toolforce product pages: {ok} read, {kept} kept at last price, {gone} gone")
    if products and kept > max(3, len(products) // 4):
        sys.exit(f"toolforce.ie product pages failing too: {kept} of {len(products)} not read")
    return out


def bigcommerce_top_sellers(store: str, token: str) -> list[dict]:
    n = int(CFG.get("top_sellers", 40))
    url = f"https://api.bigcommerce.com/stores/{store}/v3/catalog/products"
    params = {
        "sort": "total_sold", "direction": "desc", "limit": n,
        "is_visible": "true",
        "include_fields": "name,sku,mpn,upc,gtin,price,sale_price,"
                          "calculated_price,cost_price,custom_url,total_sold",
    }
    r = requests.get(url, params=params, timeout=30, headers={
        "X-Auth-Token": token, "Accept": "application/json"})
    r.raise_for_status()
    incl = bool(CFG.get("toolforce_prices_include_vat", True))
    base = CFG["toolforce"]["base_url"].rstrip("/")
    out = []
    for p in r.json()["data"]:
        live = p.get("sale_price") or p.get("calculated_price") or p.get("price")
        cost = p.get("cost_price") or None
        out.append({
            "name": p["name"],
            "sku": p.get("sku") or "",
            "codes": [c for c in {p.get("mpn"), p.get("sku"), p.get("upc"),
                                  p.get("gtin")} if c],
            "price": inc_vat(float(live), incl),
            "cost_ex_vat": float(cost) if cost else None,
            "total_sold": p.get("total_sold", 0),
            "url": base + (p.get("custom_url") or {}).get("url", "/"),
        })
    return out


def csv_products(path: Path) -> list[dict]:
    """products.csv columns: name,sku,mpn,price_inc_vat,url[,cost_ex_vat]"""
    out = []
    with path.open(newline="", encoding="utf-8") as f:
        for row in csv.DictReader(f):
            out.append({
                "name": row["name"],
                "sku": row.get("sku", ""),
                "codes": [c for c in {row.get("mpn"), row.get("sku")} if c],
                "price": float(row["price_inc_vat"]),
                "cost_ex_vat": float(row["cost_ex_vat"]) if row.get("cost_ex_vat") else None,
                "total_sold": None,
                "url": row.get("url", ""),
            })
    return out


# ------------------------------------------------------ competitor lookups
ACCESSORY_WORDS = ("to fit", "replacement", "suitable for", "compatible with", "spare ")
PACK_RE = re.compile(r"\b(\d+)\s*-?\s*(?:pk|pack|pcs?|pce|pieces?)\b|\b(?:pack|box|tub|tin|pk)\s+of\s+(\d+)", re.I)


def pack_count(title: str) -> int:
    """'(10 Pack)', '3Pk', 'Box of 100' -> the count; nothing stated -> 1."""
    m = PACK_RE.search(title or "")
    if m:
        return int(m.group(1) or m.group(2))
    return 2 if re.search(r"\btwin\s*pack\b", title or "", re.I) else 1


def matches(product: dict, title: str, extra: str = "") -> bool:
    low = title.lower()
    if product.get("extra_top") and pack_count(product["name"]) != pack_count(title):
        return False  # consumables (discs, batteries): a single vs a 10/100 pack is a different price
    if any(w in low for w in ACCESSORY_WORDS) and not any(w in product["name"].lower() for w in ACCESSORY_WORDS):
        return False  # a part/accessory for the product, not the product itself
    # mains voltage: a 110V site tool and the 230/240V one share a model code (DWE7485-LX / -GB)
    ours = product["name"].lower()
    v110 = lambda t: re.search(r"\b110\s?v", t) is not None
    v240 = lambda t: re.search(r"\b2[34]0\s?v", t) is not None
    if (v110(low) and not v110(ours)) or (v110(ours) and v240(low) and not v110(low)):
        return False
    want = {norm(c) for c in product["codes"] if len(norm(c)) >= 4}
    # drop spec values picked up from names ("18/54V", "5.0Ah", "125mm"): not model codes
    want = {w for w in want if not re.fullmatch(r"\d+(V|AH|MM|W|NM|L|KG)", w)}
    have = tokens(title) | tokens(extra)
    # also join neighbouring words so "m18 b5" (e.g. from a URL handle) matches "M18B5"
    words = [norm(w) for w in (title + " " + extra).replace("-", " ").split() if norm(w)]
    have |= {a + b for a, b in zip(words, words[1:])}
    have |= {a + b + c for a, b, c in zip(words, words[1:], words[2:])}
    hit = want & have
    if hit and all(h.isdigit() for h in hit) and product.get("brand"):
        # a bare number like "70050" is too common on its own: need the brand too
        brand = norm(product["brand"].split()[0])
        if brand and brand not in have:
            return False
    return bool(hit)


# ------------------------------------------------- product variants (3 Dec 2026)
# A rival page with several options (bare tool / kit, 2.0Ah / 5.0Ah, single / pack of 5, 110V / 230V, or
# "twinpack only" / "twinpack + router") has one price per option; the first option is often not our item
# (Tool Source DUN461WRT read the EUR 195 "Bare Tool" option, kit EUR 330). pick_variant() takes the option
# whose code is ours, else the only option whose kit/bare, Ah, pack and voltage words fit our product.
# No clear winner (and the candidates' prices differ) -> None: the price is skipped rather than guessed.
_BARE_RE = re.compile(r"\b(bare|body[\s-]*only|tool[\s-]*only|unit[\s-]*only|naked|skin[\s-]*only|solo)\b", re.I)
_KIT_RE = re.compile(r"\b(kit|batter(?:y|ies)|charger|\d+(?:\.\d+)?\s?ah)\b", re.I)
_AH_RE = re.compile(r"(\d+(?:\.\d+)?)\s?ah\b", re.I)


def _traits(text: str, sku: str = "", brand: str = "") -> dict:
    t = text or ""
    bare = True if _BARE_RE.search(t) else (False if _KIT_RE.search(t) else None)
    if bare is None and sku and (brand or "").split()[:1] and brand.split()[0].lower() in ("makita", "dewalt", "milwaukee"):
        # maker codes: Makita ...Z, DeWalt ...N / ...NT, Milwaukee ...-0 are the bare tool
        s = re.sub(r"-(XJ|GB|QW|GB1)$", "", sku.strip().upper())
        if re.search(r"(\d[A-Z]*Z|\dNT?|-0[A-Z]?)$", s):
            bare = True
    m = PACK_RE.search(t)
    pack = int(m.group(1) or m.group(2)) if m else (1 if re.search(r"\b(single|1\s*x\s*\d+\s*mm)\b", t, re.I) and not _KIT_RE.search(t) else None)
    v = "110" if re.search(r"\b110\s?v", t, re.I) else ("230" if re.search(r"\b2[34]0\s?v", t, re.I) else None)
    return {"bare": bare, "ah": {float(a) for a in _AH_RE.findall(t)}, "pack": pack, "v": v}


def _strip_common(titles: list[str]) -> list[str]:
    """Drop the words every option title shares at the start/end (Ray Grahams repeats the product name)."""
    ws = [t.split() for t in titles]
    if len(ws) < 2:
        return titles
    i = 0
    while all(len(w) > i for w in ws) and len({w[i] for w in ws}) == 1:
        i += 1
    j = 0
    while all(len(w) > i + j for w in ws) and len({w[-1 - j] for w in ws}) == 1:
        j += 1
    return [" ".join(w[i:len(w) - j]) for w in ws]


def pick_variant(product: dict, variants: list[dict]):
    """variants: [{title, sku, codes(list), price, ...}]. Returns the one that is our product, or None."""
    vs = [v for v in variants if v.get("price")]
    if not vs:
        return None
    if len({round(float(v["price"]), 2) for v in vs}) == 1:
        return vs[0]  # every option costs the same: no ambiguity in the price
    want = {norm(c) for c in [product["sku"], *product.get("codes", [])] if len(norm(c)) >= 5}
    main = {norm(product["sku"]), norm(re.sub(r"-(XJ|GB|QW|GB1)$", "", product["sku"], flags=re.I))}
    names = _strip_common([v.get("title") or "" for v in vs])  # the words that tell the options apart
    def code_hit(v, nm):
        for c in [v.get("sku"), *(v.get("codes") or [])]:
            n = norm(c)
            if len(n) >= 5 and (n in want or (len(n) >= 12 and any(w.startswith(n) for w in want))):
                return True
        return bool(main & tokens(nm))
    hits = [(v, nm) for v, nm in zip(vs, names) if code_hit(v, nm)]
    if hits:
        if len({round(float(v["price"]), 2) for v, _ in hits}) == 1:
            return hits[0][0]
        pairs = hits  # several options carry our code (Ray Grahams DRA25832 single / pack of 5): narrow by words
    else:
        pairs = list(zip(vs, names))
    ours = _traits(product["name"], product["sku"], product.get("brand", ""))
    ok, agree = [], []
    for v, nm in pairs:
        t = _traits(nm)
        if re.search(r"(&|\+|\bwith\b|\bplus\b|\bfree\b)", nm, re.I) and not re.search(r"\bonly\b", nm, re.I) \
                and not re.search(r"\b(batter|charger|case|ah\b)", nm, re.I):
            continue  # an option bundling another tool ("Twinpack & 1/2\" Router")
        bad = ((ours["bare"] is not None and t["bare"] is not None and ours["bare"] != t["bare"])
               or (ours["ah"] and t["ah"] and not ours["ah"] & t["ah"])
               or ((ours["pack"] or 1) != (t["pack"] or 1) if (ours["pack"] or t["pack"]) else False)
               or (t["v"] == "110" and ours["v"] != "110") or (ours["v"] == "110" and t["v"] not in (None, "110")))
        if bad:
            continue
        ok.append(v)
        if (ours["bare"] is not None and t["bare"] == ours["bare"]) or (ours["ah"] and ours["ah"] & t["ah"]) \
                or (ours["pack"] and t["pack"] == ours["pack"]) or (ours["v"] and t["v"] == ours["v"]):
            agree.append(v)
    for group in (ok, agree):
        if group and len({round(float(v["price"]), 2) for v in group}) == 1:
            return group[0]
    return None


def with_was(res: dict, was: float | None) -> dict:
    """Add the rival's own crossed-out 'was' price (inc VAT) when its page shows one above the
    current price (5 Dec 2026): tells a temporary sale from a standing price. RRP/list prices are not used."""
    if was and res.get("price") and res["price"] + 0.5 < was < res["price"] * 3:  # >€0.50 off, as UC()
        res["was"] = round(was, 2)
    return res


def shopify_variants(base: str, handle: str) -> list[dict]:
    """All options of a Shopify product from /products/HANDLE.js (prices in cents)."""
    d = get(f"{base}/products/{handle}.js").json()
    return [{"title": v.get("title") or "", "sku": v.get("sku") or "", "codes": [v.get("barcode") or ""],
             "price": (v.get("price") or 0) / 100, "available": v.get("available"),
             "was": (v.get("compare_at_price") or 0) / 100}
            for v in d.get("variants") or []]


def shopify_suggest(comp: dict, product: dict):
    base = comp["base_url"].rstrip("/")
    for code in product["codes"]:
        url = (f"{base}/search/suggest.json?q={quote_plus(code)}"
               "&resources[type]=product&resources[limit]=10")
        try:
            items = get(url).json()["resources"]["results"]["products"]
        except Exception as e:  # noqa: BLE001
            _lookup_error(comp, e)
            continue
        for it in items:
            if matches(product, it.get("title", ""), it.get("handle", "").replace("-", " ")):
                price, title, stock = money(it.get("price")), it.get("title"), bool(it.get("available", True))
                was = money(it.get("compare_at_price_max")) if money(it.get("compare_at_price_min")) == money(it.get("compare_at_price_max")) else None
                if money(it.get("price_min")) != money(it.get("price_max")) and it.get("handle"):
                    # options at different prices: suggest.json's price is the first/cheapest option
                    try:
                        v = pick_variant(product, shopify_variants(base, it["handle"]))
                    except Exception as e:  # noqa: BLE001
                        _lookup_error(comp, RuntimeError(f"variants of {it['handle']}: {e}"))
                        continue
                    if v is None:  # skip the price rather than guess (and don't fall through to a lesser match)
                        print(f"  {comp['name']}: {it['handle']} has options at different prices, none clearly ours: skipped")
                        return None
                    price, title, was = v["price"], f"{title} ({v['title']})", v.get("was")
                    stock = bool(v.get("available", True))
                return with_was({
                    "price": inc_vat(price, comp["prices_include_vat"]),
                    "url": urljoin(base, it.get("url", "").split("?")[0]),
                    "title": title,
                    "in_stock": stock,
                }, inc_vat(was, comp["prices_include_vat"]) if was else None)
    return None


def bigcommerce_search(comp: dict, product: dict):
    base = comp["base_url"].rstrip("/")
    for code in product["codes"]:
        url = f"{base}/search.php?search_query={quote_plus(code)}"
        try:
            soup = BeautifulSoup(get(url).text, "html.parser")
        except Exception as e:  # noqa: BLE001
            _lookup_error(comp, e)
            continue
        cards = soup.select("article.card, li.product, .productGrid .product")
        for card in cards[:15]:
            t = card.select_one(".card-title a, h4 a, h3 a")
            if not t:
                continue
            title = t.get_text(" ", strip=True)
            text = card.get_text(" ", strip=True)
            if not matches(product, title, text[:200]):
                continue
            m = re.search(r"€\s*([\d,]+\.\d{2})\s*\(Inc\.?\s*VAT\)", text, re.I)
            nw = card.select_one("[data-product-non-sale-price-with-tax]")
            was = money(nw.get_text()) if nw else None
            if not was:
                nx = card.select_one("[data-product-non-sale-price-without-tax]")
                was = inc_vat(money(nx.get_text()) if nx else None, False)
            if m:
                price = float(m.group(1).replace(",", ""))
            else:
                p = card.select_one(".price--withTax, .price")
                price = inc_vat(money(p.get_text() if p else None),
                                comp["prices_include_vat"])
            if price is None:
                continue
            return with_was({
                "price": price,
                "url": t["href"].split("?")[0],
                "title": title,
                "in_stock": "out of stock" not in text.lower(),
            }, was)
    return None


_URL_MAP: dict[tuple[str, str], str] | None = None


def url_map(comp: dict, product: dict):
    """competitor_urls.csv columns: competitor,sku,url"""
    global _URL_MAP
    if _URL_MAP is None:
        _URL_MAP = {}
        p = ROOT / "competitor_urls.csv"
        if p.exists():
            with p.open(newline="", encoding="utf-8") as f:
                for row in csv.DictReader(f):
                    _URL_MAP[(row["competitor"].strip(), norm(row["sku"]))] = row["url"].strip()
    url = None
    for code in [product["sku"], *product["codes"]]:
        url = _URL_MAP.get((comp["name"], norm(code)))
        if url:
            break
    if not url:
        return None
    price = title = stock = None
    info, len_text = "", 0
    for attempt in range(2):  # busy sites (Caulfield) sometimes send a page with no price: wait and try once more
        if attempt:
            time.sleep(5)
        try:
            r = get(url)
            len_text = len(r.text)
            price, title, stock = product_page_price(r.text)
            info = f"(HTTP {r.status_code}, {len(r.text)} chars, final {r.url}, title {title[:60]!r})"
        except Exception as e:  # noqa: BLE001
            _lookup_error(comp, e)
        if price is not None:
            break
    if price is None:
        print(f"  {comp['name']}: no price on saved page {url} {info}")
        if info and len_text < 20000:
            _fail_lookup()  # a short page with no price is a degraded / busy page, not a removed product
        return None
    return {"price": inc_vat(price, comp["prices_include_vat"]), "url": url,
            "title": title, "in_stock": stock}


def product_page_price(html: str):
    """Read price from JSON-LD, then meta tags, then itemprop."""
    soup = BeautifulSoup(html, "html.parser")
    title = soup.title.get_text(strip=True) if soup.title else ""
    for s in soup.find_all("script", type="application/ld+json"):
        try:
            data = json.loads(s.string or "")
        except Exception:  # noqa: BLE001
            continue
        for node in (data if isinstance(data, list) else data.get("@graph", [data])):
            if not isinstance(node, dict) or "Product" not in str(node.get("@type")):
                continue
            offers = node.get("offers") or {}
            if isinstance(offers, list):
                offers = offers[0] if offers else {}
            price = offers.get("price") or offers.get("lowPrice")
            if price:
                avail = str(offers.get("availability", "InStock"))
                return float(price), node.get("name", title), "OutOfStock" not in avail
    for sel in ['meta[property="product:price:amount"]', 'meta[itemprop="price"]',
                '[itemprop="price"]']:
        el = soup.select_one(sel)
        if el:
            v = el.get("content") or el.get_text()
            if money(v):
                # stock from the page's schema.org availability meta when it has one (Powertool-platform
                # pages: meta itemprop=availability OutOfStock); no meta = assume in stock as before
                av = soup.select_one('meta[itemprop="availability"], link[itemprop="availability"], '
                                     'meta[property="product:availability"], meta[property="og:availability"]')
                av = (av.get("content") or av.get("href") or "") if av else ""
                stock = not re.search(r"out ?of ?stock|oos|discontinued|soldout|sold out", av, re.I)
                return money(v), title, stock
    return None, title, True


def _mz_price(block, default_inc: bool):
    """Price from a Powertool/Toolfix price block: sale price first, then
    the block text; the block's own Inc./Ex. VAT tag decides VAT."""
    sale = block.select_one(".mz_salePrice")
    price = money((sale or block).get_text(" ", strip=True))
    if price is None:
        return None
    tag = block.select_one(".mz_taxTag")
    inc = default_inc if not tag else "inc" in tag.get_text().lower()
    return inc_vat(price, inc)


def _mz_was(block, default_inc: bool):
    """The crossed-out price (.mz_prevPrice) in a Powertool/Toolfix price block, same VAT tag."""
    prev = block.select_one(".mz_prevPrice") if block else None
    was = money(prev.get_text(" ", strip=True)) if prev else None
    if not was:
        return None
    tag = block.select_one(".mz_taxTag")
    return inc_vat(was, default_inc if not tag else "inc" in tag.get_text().lower())


def powertool_search(comp: dict, product: dict):
    """powertool.ie (custom platform). An exact code jumps straight to the
    product page; otherwise a results list. Prices shown ex VAT."""
    base = comp["base_url"].rstrip("/")
    # The search finds nothing for a full code with a suffix ("M18FSAGV115XPDB-0")
    # but finds it without one; the matcher still demands the exact code.
    queries = []
    for code in product["codes"]:
        c = code.replace(" ", "")
        for q in (code, c, c.rsplit("-", 1)[0] if "-" in c else ""):
            if len(q) >= 5 and q not in queries:
                queries.append(q)
    for code in queries:
        try:
            r = get(f"{base}/search/keywords/?keywords={quote_plus(code)}")
        except Exception as e:  # noqa: BLE001
            _lookup_error(comp, e)
            continue
        soup = BeautifulSoup(r.text, "html.parser")
        det = soup.select_one("#mz_det_price")
        if det:
            t = soup.select_one("#mz_prodDetailTitle")
            title = t.get_text(" ", strip=True) if t else ""
            if matches(product, title):
                canon = soup.select_one('link[rel="canonical"]')
                av = soup.select_one('meta[itemprop="availability"]')
                stock = None if not av else "instock" in av.get("content", "").lower()
                return with_was({"price": _mz_price(det, comp["prices_include_vat"]),
                        "url": canon["href"] if canon else r.url, "title": title, "in_stock": stock},
                        _mz_was(det, comp["prices_include_vat"]))
            continue
        for h3 in soup.select(".mz_list_priInfo h3")[:15]:
            a = h3.find("a")
            if not a:
                continue
            title = a.get_text(" ", strip=True)
            if not matches(product, title):
                continue
            h4 = h3.find_next("h4")
            price = _mz_price(h4, comp["prices_include_vat"]) if h4 else None
            if price is None:
                continue
            return with_was({"price": price,
                    "url": urljoin(base, a["href"].split("?")[0]), "title": title, "in_stock": None},
                    _mz_was(h4, comp["prices_include_vat"]))
    return None


def carey_search(comp: dict, product: dict):
    """careytools.com search box API returns product links + titles; the
    price comes from the product page JSON-LD (inc VAT)."""
    base = comp["base_url"].rstrip("/")
    for code in product["codes"]:
        try:
            html = get(f"{base}/application/api/careys_search_box.php?search={quote_plus(code)}").text
        except Exception as e:  # noqa: BLE001
            _lookup_error(comp, e)
            continue
        soup = BeautifulSoup(html, "html.parser")
        for a in soup.select('a[href*="/products/"]')[:10]:
            t = a.select_one(".search_box_title")
            title = t.get_text(" ", strip=True) if t else a.get_text(" ", strip=True)
            if not matches(product, title):
                continue
            url = urljoin(base, a["href"])
            try:
                page = get(url).text
            except Exception as e:  # noqa: BLE001
                _lookup_error(comp, e)
                continue
            # JSON-LD offers.price is the inc-VAT price (ex-VAT x 1.23, unrounded);
            # the "€X (Inc. VAT)" text on the page is a promo banner, not this product.
            m = re.search(r'"offers"\s*:\s*\{[^}]*?"price"\s*:\s*"?([\d.]+)', page)
            if not m:
                continue
            stock = re.search(r'"availability"\s*:\s*"[^"]*/(\w+)"', page)
            return {"price": round(float(m.group(1)), 2), "url": url, "title": title,
                    "in_stock": not (stock and stock.group(1) == "OutOfStock")}
    return None


def woo_store(comp: dict, product: dict):
    """WooCommerce Store API: /wp-json/wc/store/v1/products?search=CODE.
    Matches on the title and the shop's own SKU field (some titles omit the brand)."""
    base = comp["base_url"].rstrip("/")
    for code in product["codes"]:
        url = f"{base}/wp-json/wc/store/v1/products?search={quote_plus(code)}&per_page=5"
        try:
            items = get(url).json()
        except Exception as e:  # noqa: BLE001
            _lookup_error(comp, e)
            continue
        if not isinstance(items, list):
            continue
        for it in items:
            title = re.sub(r"<[^>]+>", " ", it.get("name") or "")
            extra = (it.get("sku") or "") + " " + (it.get("slug") or "").replace("-", " ")
            if comp.get("brand_in_title") is False:
                extra += " " + (product.get("brand") or "")
            if not matches(product, title, extra):
                continue
            if is_bad(comp["name"], product["sku"], it.get("permalink")):
                continue  # url-blocked wrong listing (e.g. a spare part naming the code): try the next hit
            pr = it.get("prices") or {}
            try:
                val = int(pr.get("price")) / 10 ** int(pr.get("currency_minor_unit", 2))
            except (TypeError, ValueError):
                continue
            if not val:
                continue
            try:
                reg = int(pr.get("regular_price")) / 10 ** int(pr.get("currency_minor_unit", 2)) if it.get("on_sale") else None
            except (TypeError, ValueError):
                reg = None
            return with_was({
                "price": inc_vat(val, comp["prices_include_vat"]),
                "url": it.get("permalink"),
                "title": title.strip(),
                "in_stock": it.get("is_in_stock"),
            }, inc_vat(reg, comp["prices_include_vat"]) if reg else None)
    return None


def mds_search(comp: dict, product: dict):
    """mdstools.ie (Maurice Doody Sales) search page /search/CODE/1: .pb_box
    blocks with .pb_title link and .pb_inc_vat price; 'OUT OF STOCK' button."""
    base = comp["base_url"].rstrip("/")
    for code in product["codes"]:
        try:
            html = get(f"{base}/search/{quote_plus(code)}/1").text
        except Exception as e:  # noqa: BLE001
            _lookup_error(comp, e)
            continue
        soup = BeautifulSoup(html, "html.parser")
        for box in soup.select(".pb_box")[:12]:
            a = box.select_one(".pb_title a")
            if not a:
                continue
            title = a.get_text(" ", strip=True)
            if not matches(product, title, a.get("href", "").replace("-", " ")):
                continue
            # on sale the box shows .wasprice (inc VAT, = the page's "WAS" ex VAT x 1.23) + .nowprice; both
            # carry the class "hidden" otherwise (checked 5 Dec 2026 on the M18 F2LM46 mower: was 1,088.55, now 867.15)
            wp = box.select_one(".wasprice")
            on_sale = wp is not None and "hidden" not in (wp.get("class") or [])
            inc = box.select_one(".nowprice .pb_inc_vat" if on_sale else ".mainprice .pb_inc_vat") or box.select_one(".pb_inc_vat")
            price = money(inc.get_text(" ", strip=True)) if inc else None
            if not price:
                continue
            return with_was({"price": price, "url": urljoin(base, a["href"]), "title": title,
                    "in_stock": "OUT OF STOCK" not in box.get_text(" ", strip=True).upper()},
                    money(wp.get_text(" ", strip=True)) if on_sale else None)
    return None


def howden_search(comp: dict, product: dict):
    """howdentools.com (Howden Tools, Co. Cavan; custom PHP shop, EUR by default).
    /search/CODE/1 lists .product_block cards with the shop's SKU in .product_sku
    (titles carry no codes), stock in .product_stock (instock / nostock = 'Coming
    Soon') and an inc VAT price block: .nowprice when on sale, else .mainprice."""
    base = comp["base_url"].rstrip("/")
    for code in product["codes"]:
        try:
            html = get(f"{base}/search/{quote_plus(code)}/1").text
        except Exception as e:  # noqa: BLE001
            _lookup_error(comp, e)
            continue
        soup = BeautifulSoup(html, "html.parser")
        for box in soup.select(".product_block")[:15]:
            a = box.select_one(".product_title a")
            sku = box.select_one(".product_sku")
            if not a or not sku:
                continue
            title = a.get_text(" ", strip=True)
            if not matches(product, title, sku.get_text(" ", strip=True)):
                continue
            inc = box.select_one(".incvatprice")
            el = None
            if inc:
                for sel in (".nowprice", ".mainprice"):
                    el = next((d for d in inc.select(sel) if "hidden" not in (d.get("class") or [])), None)
                    if el:
                        break
            txt = el.get_text(" ", strip=True) if el else ""
            if "€" not in txt:
                continue  # not a EUR price (shop has a £ switch)
            price = money(txt)
            if not price:
                continue
            st = box.select_one(".product_stock")
            stock = None if not st else "instock" in (st.get("class") or [])
            return {"price": round(price, 2), "url": urljoin(base, a["href"]), "title": title,
                    "in_stock": stock}
    return None


def micksgarage_search(comp: dict, product: dict):
    """micksgarage.com (Dublin; Angular site). Its search API
    liveservices.micksgarage.com/productservice/api/products/getgroups takes
    {"Keyword": CODE} and returns products with Title, StockRef (the maker's
    code), SellPrice (EUR inc VAT, as shown on the page) and stock quantities
    per warehouse/supplier (the page says 'In stock' when any is above 0)."""
    api = comp.get("api_url", "https://liveservices.micksgarage.com/productservice/api/products/getgroups")
    base = comp["base_url"].rstrip("/")
    for code in product["codes"]:
        body = {"Keyword": code, "GroupingParams": {"GroupingField": "Department"}, "Rows": 20}
        try:
            data = get(api, method="POST", json=body).json()
        except Exception as e:  # noqa: BLE001
            _lookup_error(comp, e)
            continue
        for g in data.get("Groups") or []:
            for it in (g.get("Products") or [])[:10]:
                if it.get("ModelID"):
                    continue  # car-specific part, never one of our tools
                title = it.get("Title") or it.get("Name") or ""
                extra = f"{it.get('StockRef') or ''} {it.get('brand') or ''}"
                if not matches(product, title, extra):
                    continue
                price = it.get("SellPrice")
                if not price:
                    continue
                qty = sum(float(v or 0) for k, v in it.items() if k.startswith("Quantity") and isinstance(v, (int, float)))
                stock = qty > 0 or bool(it.get("InDublinDC") or it.get("InSwinfordDC"))
                url = f"{base}/d/{it.get('DepartmentRoute')}/products/{it.get('id')}"
                if it.get("TitleRoute"):
                    url += "/" + it["TitleRoute"]
                return {"price": round(float(price), 2), "url": url, "title": title, "in_stock": stock}
    return None

RG_READY = {"done": False}


def _raygrahams_setup(base: str) -> None:
    """Ray Grahams shows GBP to a new visitor. Its own currency (Euro, id 7) and
    delivery-country (Ireland, id 43) drop-downs are ASP.NET postbacks; the choice
    sticks to the anonymous-customer cookie, and Ireland switches prices to Irish
    VAT (23%) as an ROI buyer sees them. Done once per run."""
    html = get(base + "/").text
    for target, field, value in (("CurrencySelector1$ddlCurrencies", "CurrencySelector1$ddlCurrencies", "7"),
                                 ("CountrySelector1$countryOrigin", "CountrySelector1$countryOrigin", "43")):
        form = BeautifulSoup(html, "html.parser").find("form", id="aspnetForm")
        if form is None:
            raise RuntimeError("Ray Grahams: page form not found")
        data = {i["name"]: i.get("value", "") for i in form.find_all("input")
                if i.get("name") and i.get("type") in ("hidden", "text", None)}
        for sel in form.find_all("select"):  # keep the other drop-down's current choice
            opt = sel.find("option", selected=True) or sel.find("option")
            if sel.get("name") and opt is not None:
                data[sel["name"]] = opt.get("value", "")
        data["__EVENTTARGET"] = "ctl00$ctl00$" + target
        data["ctl00$ctl00$" + field] = value
        html = get(base + "/", method="POST", data=data).text
    RG_READY["done"] = True


def raygrahams_search(comp: dict, product: dict):
    """raygrahams.com (Ray Grahams Ltd, Newtownards, NI; nopCommerce on ASP.NET,
    ships free to UK & Ireland). Its search-box API ProductAutoComplete.asmx/MultiMatch
    (POST searchQuery=CODE) returns products with label, sku (the maker's code) and
    link; the product page's JSON-LD Product gives price, priceCurrency and
    schema.org availability. Euro + Ireland delivery set once per run (Irish VAT)."""
    base = comp["base_url"].rstrip("/")
    if not RG_READY["done"]:
        _raygrahams_setup(base)
    for code in product["codes"]:
        try:
            items = get(f"{base}/ProductAutoComplete.asmx/MultiMatch", method="POST",
                        data={"searchQuery": code}).json()
        except Exception as e:  # noqa: BLE001
            _lookup_error(comp, e)
            continue
        for it in (items or [])[:10]:
            if not it.get("sku") or not it.get("link"):
                continue  # a department / brand suggestion
            title = it.get("label") or ""
            if not matches(product, title, it["sku"]):
                continue
            html = get(it["link"]).text
            name = title  # search-box label: the clean product title
            nodes = []
            for blk in re.findall(r'<script type="application/ld\+json">(.*?)</script>', html, re.S):
                try:
                    d = json.loads(blk)
                except ValueError:
                    continue
                for o in (d if isinstance(d, list) else [d]):
                    if isinstance(o, dict) and o.get("@type") == "Product" and o.get("offers"):
                        off = o["offers"][0] if isinstance(o["offers"], list) else o["offers"]
                        nodes.append({"title": o.get("name") or "", "sku": o.get("sku") or "",
                                      "codes": [o.get("mpn") or "", o.get("gtin13") or ""],
                                      "price": float(off.get("price") or 0), "offer": off})
            # a page with options (230V / 110V, single / pack of 5, "twinpack only" / "+ router") lists one
            # Product per option: take the one that is ours (pick_variant), never just the search box's sku
            # (M18FPP2A3-502X's search sku KITMILWAUKEE10 is the twinpack + router option, EUR 1,174.87)
            v = nodes[0] if len(nodes) == 1 else pick_variant(product, nodes)
            if len(nodes) > 1 and v is None:
                print(f"  {comp['name']}: {it['link']} has options at different prices, none clearly ours: skipped")
            offer = v["offer"] if v else None
            if not offer or offer.get("priceCurrency") != "EUR" or not offer.get("price"):
                continue  # not a EUR price (shop defaults to GBP)
            av = str(offer.get("availability") or "")
            stock = True if av.endswith("InStock") else False if av.endswith(("OutOfStock", "SoldOut", "Discontinued")) else None
            url = (offer.get("url") or it["link"]).split("?")[0]
            return {"price": round(float(offer["price"]), 2), "url": url, "title": name, "in_stock": stock}
    return None


def _kick_page(url: str):
    """Product page on a Kick-built Magento shop (brooksonline.ie, mcmahons.ie): the
    page's own schema.org Offer (EUR inc VAT, as shown) + availability, and the page
    title/meta keywords, which carry the maker's code when the product name doesn't."""
    html = get(url).text
    m = re.search(r'"@type":"http:\\/\\/schema\.org\\/Offer","price":([\d.]+)[^}]*?"availability":"http:\\/\\/schema\.org\\/(\w+)"', html)
    if not m:
        return None
    soup = BeautifulSoup(html, "html.parser")
    h1 = soup.select_one("h1.page-title, h1")
    kw = soup.select_one('meta[name="keywords"]')
    t = soup.title.get_text(" ", strip=True) if soup.title else ""
    return {"price": round(float(m.group(1)), 2), "in_stock": m.group(2) == "InStock",
            "name": h1.get_text(" ", strip=True) if h1 else t,
            "meta": f"{t} {kw.get('content', '') if kw else ''}"}


def _kick_list(html: str, base: str) -> list[tuple[str, str]]:
    """(title, url) of the products on a search page: the product grid when the
    page renders it (McMahons), else the GTM view_item_list (Brooks loads its grid by script)."""
    soup = BeautifulSoup(html, "html.parser")
    out = [(a.get_text(" ", strip=True), urljoin(base, a["href"]))
           for a in soup.select("li.product-item a.product-name, li.product-item a.product-item-link") if a.get("href")]
    if not out:
        for m in re.finditer(r'"item_name":"((?:[^"\\]|\\.)*)","item_url":"((?:[^"\\]|\\.)*)"', html):
            out.append((json.loads(f'"{m.group(1)}"'), json.loads(f'"{m.group(2)}"')))
    return list(dict.fromkeys(out))


def kick_magento_search(comp: dict, product: dict):
    """Magento 2 shops built by We Are Kick (Brooks = brooksonline.ie, McMahons =
    mcmahons.ie). Search /catalogsearch/result/?q=CODE; a title match is confirmed on
    its product page (price inc VAT + InStock/OutOfStock from the page's schema.org Offer).
    Brooks names Abracs items without the code (it is only in the page title/keywords),
    so for extra_top_sellers a second search by the product's first words checks up to
    3 listings' pages for the code."""
    base = comp["base_url"].rstrip("/")
    def found(title, url, page):
        return {"price": page["price"], "url": url.split("?")[0], "title": title, "in_stock": page["in_stock"]}
    for code in product["codes"]:
        try:
            html = get(f"{base}/catalogsearch/result/?q={quote_plus(code)}").text
        except Exception as e:  # noqa: BLE001
            _lookup_error(comp, e)
            continue
        for title, url in _kick_list(html, base)[:15]:
            if not matches(product, title, url.rsplit("/", 1)[-1].replace("-", " ")):
                continue
            page = _kick_page(url)
            if page:
                return found(title, url, page)
    if product.get("extra_top"):
        words = [w for w in re.split(r"\s+", product["name"]) if w and not any(norm(w) == norm(c) for c in product["codes"])]
        q = " ".join(words[:3])
        try:
            html = get(f"{base}/catalogsearch/result/?q={quote_plus(q)}").text
        except Exception as e:  # noqa: BLE001
            _lookup_error(comp, e)
            return None
        want = {norm(c) for c in product["codes"]}
        tried = 0
        for title, url in _kick_list(html, base)[:15]:
            if tried >= 3:
                break
            if pack_count(product["name"]) != pack_count(title):
                continue
            tried += 1
            page = _kick_page(url)
            if page and want & tokens(page["meta"]) and matches(product, title, page["meta"]):
                return found(title, url, page)
    return None


ADAPTERS = {
    "kick_magento_search": kick_magento_search,
    "raygrahams_search": raygrahams_search,
    "howden_search": howden_search,
    "micksgarage_search": micksgarage_search,
    "mds_search": mds_search,
    "woo_store": woo_store,
    "shopify_suggest": shopify_suggest,
    "bigcommerce_search": bigcommerce_search,
    "url_map": url_map,
    "powertool_search": powertool_search,
    "carey_search": carey_search,
}


# ------------------------------------------------------------------- main
def shard_spec(spec: str | None) -> tuple[int, int]:
    """'0/2' -> (0, 2). None -> (0, 1): the whole list."""
    if not spec:
        return 0, 1
    k, n = (int(x) for x in spec.split("/"))
    if not (n >= 1 and 0 <= k < n):
        sys.exit(f"bad --shard {spec}: want K/N with 0 <= K < N")
    return k, n


def collect_products(k: int = 0, n: int = 1) -> list[dict]:
    """Best sellers + pinned SKUs. With n > 1, only shard k of n: best sellers by
    position (i % n == k) and the extra pinned SKUs (in config order, those not
    already best sellers) the same way, so each shard pays for its own share of
    the toolforce.ie pinned lookups and the shards come out about the same size."""
    try:
        products = toolforce_products()
    except TFListBlocked as e:
        print(f"!! toolforce.ie search.php challenged ({e}): best seller list from the last check, "
              f"Toolforce prices from product pages")
        _set_tf_blocked()
        products = cached_top_sellers()  # then split into shards below like a fresh list
    if n == 1:
        return _refresh_cached(products + pinned_products(products))
    pins = [str(s).strip() for s in (CFG.get("pinned_skus") or []) if str(s).strip()]
    top = {norm(p["sku"]): p for p in products}
    for s in pins:  # mark before splitting: a pinned best seller keeps its tag in whichever shard gets it
        if norm(s) in top:
            top[norm(s)]["pinned"] = True
    extra = list(dict.fromkeys(s for s in pins if norm(s) not in top))
    mine_top = [p for i, p in enumerate(products) if i % n == k]
    mine_pins = [s for j, s in enumerate(extra) if j % n == k]
    print(f"Shard {k}/{n}: {len(mine_top)} of {len(products)} best sellers, "
          f"{len(mine_pins)} of {len(extra)} extra pinned SKUs")
    return _refresh_cached(mine_top + pinned_products(mine_top, mine_pins))


def _refresh_cached(products: list[dict]) -> list[dict]:
    """Rows taken from the last check (search.php challenged) get their live price + stock from their
    product pages; rows read fresh from search.php this run are left as they are."""
    cached = [p for p in products if "_prev_stock" in p]
    if not cached:
        return products
    return [p for p in products if "_prev_stock" not in p] + refresh_from_pages(cached)


def _howden_cache():
    """docs/data/howden.json, written from outside GitHub (scraper/howden.sh) because
    howdentools.com drops connections from GitHub's servers. Used when under 36 h old."""
    if os.environ.get("HOWDEN_LIVE"):
        return None
    f = DATA / "howden.json"
    try:
        j = json.loads(f.read_text())
        from datetime import datetime, timezone
        age = (datetime.now(timezone.utc) - datetime.fromisoformat(j["checked_utc"])).total_seconds()
        if age < 36 * 3600:
            print(f"Howden Tools: using howden.json from {j['checked_utc']} ({len(j['items'])} items)")
            return j["items"]
        print(f"Howden Tools: howden.json is {age / 3600:.0f} h old, ignoring it")
    except Exception:  # noqa: BLE001
        pass
    return None


HOWDEN_CACHE = None


def _url_key(u: str | None) -> str:
    """Listing URL without scheme, www., query or trailing slash (for bad_matches url compare)."""
    u = (u or "").split("?")[0].split("#")[0].strip().lower()
    return re.sub(r"^https?://(www\.)?", "", u).rstrip("/")


def is_bad(competitor: str, sku: str, url: str | None = None) -> bool:
    """config bad_matches: a hand-checked wrong rival listing. An entry with a `url` blocks only that
    listing (the rival's other, correct listing for the SKU still counts); without one, the rival's
    every listing for the SKU."""
    for b in CFG.get("bad_matches") or []:
        if b["competitor"] == competitor and norm(b["sku"]) == norm(sku):
            if not b.get("url") or url is None or _url_key(b["url"]) == _url_key(url):
                return True
    return False


# Kit check (6 Dec 2026, user): a rival listing on the same part number whose title shows a different kit
# from Toolforce's (guide rails, clamps or joining bars bundled; bare unit vs a battery kit; a different
# battery count) is kept and shown with a grey tag, but never counts as cheapest, undercut or hold.
# Title words only. "Rail compatible" / "rail circular saw" is the tool type, not rails included.
_KIT_BARE = re.compile(r"\b(body only|bare( unit| tool)?|tool only|naked|skin only)\b", re.I)
_KIT_BATTS = re.compile(r"\b(\d)\s*x\s*\d+(?:\.\d+)?\s*ah\b", re.I)
_KIT_EXTRAS = [("rails", re.compile(r"\b(guide rails?|rails)\b", re.I)),
               ("clamps", re.compile(r"\bclamps?\b", re.I)),
               ("joining bars", re.compile(r"\bjoin(ing)? bars?\b", re.I))]


_MC = None


def match_check(competitor: str | None, sku: str | None, url: str | None) -> dict | None:
    """The weekly match check's verdict on one listing (scraper/matchcheck.py, docs/data/matchcheck.json)."""
    global _MC
    if _MC is None:
        try:
            _MC = json.loads((DATA / "matchcheck.json").read_text()).get("m", {})
        except Exception:  # noqa: BLE001
            _MC = {}
    return (_MC.get(sku or "") or {}).get(f"{competitor}|{_url_key(url)}")


def is_verified(competitor: str | None, sku: str | None, url: str | None) -> bool:
    """Match check (6 Dec 2026, user): a rival listing counts as a verified same-product match only when it
    is a hand-checked page in competitor_urls.csv or the user confirmed it (config verified_matches:
    {competitor, sku, url optional}). Everything else shows "Unverified" and gives no Suggested price."""
    if not competitor or not sku:
        return False
    try:
        if hand_checked(competitor, url):
            return True
    except Exception:  # noqa: BLE001
        pass
    for v in CFG.get("verified_matches") or []:
        if v.get("competitor") == competitor and norm(v.get("sku")) == norm(sku) and (
                not v.get("url") or _url_key(v.get("url")) == _url_key(url)):
            return True
    return False


def verify_level(competitor: str | None, sku: str | None, url: str | None, title: str | None) -> str | None:
    """6 Dec 2026 (user): "c" Confirmed (hand-checked or user-confirmed), "v" Verified (the match check found the
    model number plus batteries / bare unit / pack / case agreeing), "m" Model only (model number found, nothing
    else to compare), "chg" the rival's title changed since the last match check (back to review), else None.
    Only "c" and "v" count as verified (Suggested price, listed first)."""
    mc = match_check(competitor, sku, url)
    # a changed title overrides any earlier verification, hand-checked and confirmed included (user, 6 Dec)
    if mc and mc.get("t") and title and norm(title) != mc["t"]:
        return "chg"
    if is_verified(competitor, sku, url):
        return "c"
    if not mc or not mc.get("v"):
        return None
    return "v" if len(mc.get("r") or []) >= 2 else "m"


def verify_history(competitor: str | None, sku: str | None, url: str | None, vl: str | None) -> str | None:
    """Who checked the match and when, for the popup: "Confirmed by you 6 Dec 2026", "Hand-checked",
    "Checked automatically 6 Dec 2026"."""
    def day(d):
        try:
            return dt.date.fromisoformat(str(d)[:10]).strftime("%-d %b %Y")
        except Exception:  # noqa: BLE001
            return ""
    if vl == "c":
        for v in CFG.get("verified_matches") or []:
            if v.get("competitor") == competitor and norm(v.get("sku")) == norm(sku) and (
                    not v.get("url") or _url_key(v.get("url")) == _url_key(url)):
                h = ("Confirmed by " + str(v.get("by") or "you") + " " + day(v.get("date"))).strip()
                return h + (" · " + str(v["note"]) if v.get("note") else "")
        return "Hand-checked"
    mc = match_check(competitor, sku, url)
    if mc and mc.get("d"):
        return "Checked automatically " + day(mc["d"])
    return None


def kit_diff(tf_name: str | None, title: str | None) -> str | None:
    """Short grey-tag text when the rival's title shows a different kit from Toolforce's name, else None."""
    a, b = tf_name or "", title or ""
    if not a or not b:
        return None
    extras = [w for w, rx in _KIT_EXTRAS if rx.search(b) and not rx.search(a)]
    if extras:
        return "Includes " + " & ".join(extras[:2])
    ta, tb = _KIT_BATTS.search(a), _KIT_BATTS.search(b)
    if ta and _KIT_BARE.search(b) and not _KIT_BARE.search(a):
        return "Bare unit"
    if tb and _KIT_BARE.search(a) and not _KIT_BARE.search(b):
        return "Includes batteries"
    if ta and tb and ta.group(1) != tb.group(1):
        return f"{tb.group(1)} batteries, not {ta.group(1)}"
    return None


def _row(p: dict, found: list[dict], min_gap: float, prev_img: dict, checked: str) -> dict:
    # one central point for every adapter's stored title (4 Dec 2026): HTML entities decoded
    found = [{**c, "title": clean_title(c["title"])} if c.get("title") else c for c in found]
    for c in found:  # kit check (6 Dec): re-judged every run from the current titles
        k = kit_diff(p.get("name"), c.get("title"))
        if k:
            c["kit"] = k
        else:
            c.pop("kit", None)
        mc = match_check(c.get("competitor"), p.get("sku"), c.get("url"))
        vl = verify_level(c.get("competitor"), p.get("sku"), c.get("url"), c.get("title"))
        if mc and mc.get("x") and not k and vl != "c":
            c["kit"] = mc["x"]  # a clear kit conflict on the page (bare unit vs kit)
        if vl in ("c", "v"):
            c["verified"] = True
        else:
            c.pop("verified", None)
        if vl:
            c["vl"] = vl
        else:
            c.pop("vl", None)
        vh = verify_history(c.get("competitor"), p.get("sku"), c.get("url"), vl)
        if vh:
            c["vh"] = vh
        else:
            c.pop("vh", None)
        # 6 Dec (user): a confirmed match can hold back Suggested until Toolforce's own listing is fixed
        if vl == "c" and any(v.get("hold") and v.get("competitor") == c.get("competitor") and norm(v.get("sku")) == norm(p.get("sku"))
                             for v in CFG.get("verified_matches") or []):
            c["hold"] = 1
        else:
            c.pop("hold", None)
        if mc:  # the reasons, shown in the product popup
            c["mc"] = {kk: mc[kk] for kk in ("r", "q") if mc.get(kk)}
        else:
            c.pop("mc", None)
    # Stock watch: only a shop that can actually sell it counts as undercutting us.
    live = [c for c in found if c.get("in_stock") is not False and not c.get("kit")]
    cheapest = min(live, key=lambda c: c["price"]) if live else None
    undercut = bool(cheapest and p["price"] - cheapest["price"] >= min_gap)
    oos_cheaper = [c for c in found if c.get("in_stock") is False and not c.get("kit") and p["price"] - c["price"] >= min_gap]
    hold = bool(oos_cheaper) and not undercut
    row = {
        **{k: p.get(k) for k in ("name", "sku", "brand", "rank", "price", "url", "total_sold", "tf_in_stock")},
        "pinned": bool(p.get("pinned")),
        **({"tf_price_cached": True} if p.get("tf_price_cached") else {}),  # product page not read: last price
        "image": p.get("image") or prev_img.get(p["sku"]),
        "competitors": sorted(found, key=lambda c: c["price"]),
        "cheapest": cheapest["competitor"] if cheapest else None,
        "cheapest_price": cheapest["price"] if cheapest else None,
        "gap_eur": round(p["price"] - cheapest["price"], 2) if cheapest else None,
        "gap_pct": round((p["price"] - cheapest["price"]) / p["price"] * 100, 1) if cheapest else None,
        "undercut": undercut,
        "hold": hold,
        "hold_by": min(oos_cheaper, key=lambda c: c["price"])["competitor"] if hold else None,
        "match_margin_pct": None,
    }
    if undercut and p.get("cost_ex_vat"):
        match_ex = cheapest["price"] / (1 + VAT)
        row["match_margin_pct"] = round((match_ex - p["cost_ex_vat"]) / match_ex * 100, 1)
    row["rivals_checked_utc"] = checked
    return row


STALE_MAX_DAYS = 7          # a carried (blocked) rival price is dropped after this long
CARRIED: dict[str, int] = {}  # rival -> prices carried this run because its site sent a bot check
# Shard rotation (5 Dec 2026): a rival with `shard_rotate: true` in config.yaml is read by ONE of the parallel
# shards per hourly run (Dublin hour % N == K), so its site sees a quarter of the traffic. Caulfield Industrial
# bot-checked GitHub's runners all day on 5 Dec when all 4 shards hit it at once. Other shards keep its last
# price unchanged (same read time); each product is still read about every N hours.
SHARD = (0, 1)
ROTATED: dict[str, int] = {}  # rival -> prices kept from an earlier read because it was another shard's turn
SKIP_TURN = object()


# Sanity guard (3 Dec 2026): a rival price far from ours is almost always a wrong read, not a real price -
# Powertools Ireland's DCS579T2 placeholder EUR 54,472 ex VAT, Carey's catalogue price on an out-of-stock
# DCD996N, a wrong item. Dropped (logged "implausible price") when above PRICE_MAX x ours or below
# PRICE_MIN x ours (the scraper's long-standing "different item" floor; the request said 0.3, 0.4 is kept as
# it is the stricter of the two), unless the listing is a hand-checked page in competitor_urls.csv.
PRICE_MAX, PRICE_MIN = 3.0, 0.4
IMPLAUSIBLE: list[str] = []  # log lines this run


def hand_checked(competitor: str, url: str | None) -> bool:
    url_map({"name": ""}, {"sku": "", "codes": []})  # loads competitor_urls.csv once
    k = _url_key(url)
    return bool(k) and any(c == competitor and _url_key(u) == k for (c, _), u in (_URL_MAP or {}).items())


def implausible(competitor: str, sku: str, price: float | None, ours: float | None, url: str | None) -> bool:
    if not price or not ours:
        return False
    if PRICE_MIN * ours <= price <= PRICE_MAX * ours or hand_checked(competitor, url):
        return False
    msg = f"implausible price: {sku} {competitor} EUR {price:,.2f} vs ours EUR {ours:,.2f} ({price / ours:.2f}x) {url}"
    IMPLAUSIBLE.append(msg)
    print(f"  {msg}")
    return True


def stale_expired(since: str | None, now: dt.datetime) -> bool:
    if not since:
        return False
    try:
        t = dt.datetime.strptime(since, "%Y-%m-%dT%H:%M:%SZ").replace(tzinfo=dt.timezone.utc)
    except ValueError:
        return True
    return now - t > dt.timedelta(days=STALE_MAX_DAYS)


ERROR_CARRY_HOURS = 26       # a price carried over a lookup error counts only while its read is this fresh
ERR_CARRIED: dict[str, int] = {}  # rival -> prices carried this run over a lookup error
ERR_DROPPED: dict[str, int] = {}  # rival -> errored lookups with nothing fresh enough to carry


def error_carry_ok(c: dict, read: str | None, now: dt.datetime) -> bool:
    """A rival price carried over a lookup error stays only if its real read is under ERROR_CARRY_HOURS old
    and it was not out of stock then."""
    if not read or c.get("in_stock") is False:
        return False
    try:
        t = dt.datetime.strptime(read, "%Y-%m-%dT%H:%M:%SZ").replace(tzinfo=dt.timezone.utc)
    except ValueError:
        return False
    return now - t < dt.timedelta(hours=ERROR_CARRY_HOURS)


def check_products(products: list[dict]) -> list[dict]:
    global HOWDEN_CACHE
    HOWDEN_CACHE = _howden_cache()
    comps = CFG["competitors"]
    min_gap = float(CFG.get("min_undercut_eur", 0.5))

    prev, prev_img, prev_stk, prev_rows, prev_c = {}, {}, {}, {}, {}
    latest = DATA / "latest.json"
    if latest.exists():
        try:
            for row in json.loads(latest.read_text())["products"]:
                prev_rows[row["sku"]] = row
                prev[row["sku"]] = {c["competitor"]: c["price"] for c in row["competitors"]}
                prev_c[row["sku"]] = {c["competitor"]: c for c in row["competitors"]}
                prev_stk[row["sku"]] = {c["competitor"]: (c.get("in_stock"), c.get("restocked_utc")) for c in row["competitors"]}
                if row.get("image"):
                    prev_img[row["sku"]] = row["image"]
        except Exception:  # noqa: BLE001
            pass

    aliases = {norm(k): v for k, v in (CFG.get("aliases") or {}).items()}
    for p in products:  # other codes rivals use for the same item (e.g. Makita body-only "Z")
        p["codes"] = list(dict.fromkeys([*p["codes"], *aliases.get(norm(p["sku"]), [])]))
    drop = {norm(k): {norm(c) for c in v} for k, v in (CFG.get("drop_codes") or {}).items()}
    for p in products:  # codes in a Toolforce title that belong to a different item (e.g. the kit's code on a body-only listing)
        if norm(p["sku"]) in drop:
            p["codes"] = [c for c in p["codes"] if norm(c) not in drop[norm(p["sku"])]]

    # Rolling checks (fewer requests, fewer blocks): the top N best sellers are checked at rivals every run;
    # every other product in one run out of `rolling_every`, picked by a stable hash of its SKU and the
    # Dublin hour. In between, its last rival prices are carried over against the fresh Toolforce price.
    roll_n = int(os.environ.get("ROLLING_EVERY", CFG.get("rolling_every", 1)) or 1)
    hot_n = int(CFG.get("rolling_always_top", 50))
    now_utc = dt.datetime.now(dt.timezone.utc)
    slot = dt.datetime.now(ZoneInfo("Europe/Dublin")).hour % roll_n
    # RECHECK_SKUS (comma list, workflow_dispatch input): these are checked at rivals this run whatever the rolling slot
    recheck = {norm(x) for x in os.environ.get("RECHECK_SKUS", "").split(",") if x.strip()}
    now_s = now_utc.strftime("%Y-%m-%dT%H:%M:%SZ")
    rows = []
    for i, p in enumerate(products, 1):
        old = prev_rows.get(p["sku"])
        rk = p.get("rank")
        due = (roll_n <= 1 or old is None or (rk and rk <= hot_n)
               or zlib.crc32(norm(p["sku"]).encode()) % roll_n == slot or norm(p["sku"]) in recheck)
        if not due:
            print(f"[{i}/{len(products)}] {p['name']} (rival prices carried from {old.get('rivals_checked_utc') or 'last check'})")
            keep = [c for c in old.get("competitors", []) if not is_bad(c["competitor"], p["sku"], c.get("url"))
                    and not stale_expired(c.get("stale_since_utc"), now_utc)
                    and not (c.get("carried") == "error" and not error_carry_ok(c, c.get("stale_since_utc"), now_utc))]
            odd = [c["competitor"] for c in keep if implausible(c["competitor"], p["sku"], c["price"], p["price"], c.get("url"))]
            found = [{**c, "gap": round(p["price"] - c["price"], 2),
                      "checked_utc": c.get("checked_utc") or old.get("rivals_checked_utc") or now_s}
                     for c in keep if c["competitor"] not in odd]
            row = _row(p, found, min_gap, prev_img, old.get("rivals_checked_utc") or now_s)
            row["_fresh"] = False  # rival prices not read this run (dropped before the data is written)
            if odd:
                row["rivals_implausible"] = odd
            if old.get("rivals_blocked"):
                row["rivals_blocked"] = [n for n in old["rivals_blocked"] if any(c["competitor"] == n for c in found)]
            if old.get("rivals_error"):
                row["rivals_error"] = list(old["rivals_error"])  # still no fresh verdict for these rivals
            rows.append(row)
            continue
        print(f"[{i}/{len(products)}] {p['name']}")
        found = []
        def look(comp):
            t1 = time.time()
            try:
                return _look(comp)
            finally:
                if time.time() - t1 > 20:
                    print(f"  slow: {comp['name']} took {time.time() - t1:.0f}s")
        def _look(comp):
            _TL.blocked = False
            _TL.error = False
            comp, res = _look2(comp)
            return comp, res, bool(getattr(_TL, "blocked", False)), bool(getattr(_TL, "error", False))
        def _look2(comp):
            if comp.get("shard_rotate") and SHARD[1] > 1 and dt.datetime.now(ZoneInfo("Europe/Dublin")).hour % SHARD[1] != SHARD[0]:
                return comp, SKIP_TURN
            try:
                if comp["type"] == "howden_search" and HOWDEN_CACHE is not None:
                    return comp, HOWDEN_CACHE.get(p["sku"])  # Howden blocks GitHub's servers: prices come from howden.json
                try:
                    res = ADAPTERS[comp["type"]](comp, p)
                except Exception as e:  # noqa: BLE001  (search failed: still try the saved page)
                    _lookup_error(comp, e)
                    res = None
                if not res and comp["type"] != "url_map":
                    # hand-checked page in competitor_urls.csv for titles with no code
                    res = url_map(comp, p)
                return comp, res
            except Exception as e:  # noqa: BLE001
                _lookup_error(comp, e)
                return comp, None
        with ThreadPoolExecutor(max_workers=len(comps)) as pool:
            results = list(pool.map(look, comps))  # one request at a time per site, sites in parallel
        blocked, odd, errored, skipped = [], [], [], []
        for comp, res, was_blocked, was_error in results:
            if res is SKIP_TURN:
                skipped.append(comp["name"])  # not read this run: no verdict (never a lost match)
                oc = prev_c.get(p["sku"], {}).get(comp["name"])
                if (oc and not is_bad(comp["name"], p["sku"], oc.get("url"))
                        and not stale_expired(oc.get("stale_since_utc"), now_utc)
                        and not (oc.get("carried") == "error" and not error_carry_ok(oc, oc.get("stale_since_utc"), now_utc))
                        and not implausible(comp["name"], p["sku"], oc.get("price"), p["price"], oc.get("url"))):
                    found.append({**oc, "gap": round(p["price"] - oc["price"], 2), "change": None,
                                  "checked_utc": oc.get("checked_utc") or (prev_rows.get(p["sku"]) or {}).get("rivals_checked_utc") or now_s})
                    ROTATED[comp["name"]] = ROTATED.get(comp["name"], 0) + 1
                continue
            if (not res or not res.get("price")) and was_blocked:
                # bot check / refusal, not "not listed": keep the last good price (and stock) for up to
                # STALE_MAX_DAYS, marked with when it was really read. change=None: never a new price cut.
                blocked.append(comp["name"])
                oc = prev_c.get(p["sku"], {}).get(comp["name"])
                since = oc and (oc.get("stale_since_utc") or (prev_rows.get(p["sku"]) or {}).get("rivals_checked_utc"))
                if oc and since and implausible(comp["name"], p["sku"], oc.get("price"), p["price"], oc.get("url")):
                    odd.append(comp["name"])
                elif oc and since and not stale_expired(since, now_utc) and not is_bad(comp["name"], p["sku"], oc.get("url")):
                    found.append({**oc, "gap": round(p["price"] - oc["price"], 2), "change": None, "stale_since_utc": since,
                                  "checked_utc": since})
                    CARRIED[comp["name"]] = CARRIED.get(comp["name"], 0) + 1
                    print(f"  {comp['name']}: blocked, carrying last price {oc['price']} from {since}")
                else:
                    print(f"  {comp['name']}: blocked, no recent price to carry")
                continue
            if (not res or not res.get("price")) and was_error:
                # transient error (timeout, reset, 5xx, empty page, host paused): not "not listed". The last
                # read is carried with its own read time; it only stays (and counts for undercut) while under
                # ERROR_CARRY_HOURS old and in stock, else it is dropped - but never reported as a lost match.
                errored.append(comp["name"])
                oc = prev_c.get(p["sku"], {}).get(comp["name"])
                read = oc and _entry_time(oc, prev_rows.get(p["sku"]) or {})
                if oc and is_bad(comp["name"], p["sku"], oc.get("url")):
                    pass
                elif oc and read and implausible(comp["name"], p["sku"], oc.get("price"), p["price"], oc.get("url")):
                    odd.append(comp["name"])
                elif oc and read and error_carry_ok(oc, read, now_utc):
                    found.append({**oc, "gap": round(p["price"] - oc["price"], 2), "change": None,
                                  "stale_since_utc": read, "checked_utc": read, "carried": "error"})
                    ERR_CARRIED[comp["name"]] = ERR_CARRIED.get(comp["name"], 0) + 1
                    print(f"  {comp['name']}: lookup failed, carrying last price {oc['price']} read {read}")
                else:
                    ERR_DROPPED[comp["name"]] = ERR_DROPPED.get(comp["name"], 0) + 1
                    print(f"  {comp['name']}: lookup failed, last read too old / out of stock / none: "
                          f"not shown, not a lost match")
                continue
            if not res or not res.get("price"):
                continue  # clean not-found: the site answered with no match
            if is_bad(comp["name"], p["sku"], res.get("url")):
                continue  # hand-checked: rival listing is a different item (config bad_matches)
            if implausible(comp["name"], p["sku"], res["price"], p["price"], res.get("url")):
                odd.append(comp["name"])  # wrong read or different item; not a lost match either
                continue
            before = prev.get(p["sku"], {}).get(comp["name"])
            # Back in stock: was out of stock last check, now sellable. Kept for 48h while still in stock.
            was_stk, was_rs = prev_stk.get(p["sku"], {}).get(comp["name"], (None, None))
            restocked = None
            if res.get("in_stock") is not False:
                if was_stk is False:
                    restocked = dt.datetime.now(dt.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
                elif was_rs and dt.datetime.now(dt.timezone.utc) - dt.datetime.strptime(was_rs, "%Y-%m-%dT%H:%M:%SZ").replace(tzinfo=dt.timezone.utc) < dt.timedelta(hours=48):
                    restocked = was_rs
            if restocked:
                res = {**res, "restocked_utc": restocked}
            found.append({
                "competitor": comp["name"], **res,
                "gap": round(p["price"] - res["price"], 2),
                "change": round(res["price"] - before, 2) if before else None,
                "checked_utc": now_s,  # per-listing read time: the merge keeps whichever read is newest
            })
        row = _row(p, found, min_gap, prev_img, now_s)
        row["_fresh"] = True
        if skipped:
            row["_skipped"] = skipped
        if blocked:
            row["rivals_blocked"] = blocked
        if errored:
            row["rivals_error"] = errored
        if odd:
            row["rivals_implausible"] = odd
        rows.append(row)

    if BLOCKED or CARRIED:
        print(f"Bot checks this run: {BLOCKED}; last prices carried: {CARRIED}")
    if ERR_KINDS or ERR_CARRIED or ERR_DROPPED:
        print(f"Errors by host and kind: {ERR_KINDS}")
        print(f"Extra tries used: {RETRIES}; calls rescued by them: {RETRY_SAVED}; host pauses probed: {REVIVED}")
        print(f"Lookup errors: last price carried {ERR_CARRIED}; not shown (too old / out of stock / none) {ERR_DROPPED}")
    print(f"Implausible prices dropped this run: {len(IMPLAUSIBLE)}")
    for m in IMPLAUSIBLE:
        print(f"  {m}")
    return rows


def comp_requests() -> dict[str, list[int]]:
    """Per competitor: [requests, errors] made by this process."""
    out = {}
    for c in CFG["competitors"]:
        hosts = {_host(c.get(k, "")) for k in ("base_url", "api_url") if c.get(k)}
        if c.get("type") == "micksgarage_search":
            hosts.add("liveservices.micksgarage.com")  # its API host, not base_url
        out[c["name"]] = [sum(HEALTH.get(h, [0, 0])[0] for h in hosts),
                          sum(HEALTH.get(h, [0, 0])[1] for h in hosts)]
    return out


def _entry_time(c: dict, row: dict) -> str:
    """When this rival listing was really read: a carried (bot-check) price counts from its last real read."""
    return c.get("stale_since_utc") or c.get("checked_utc") or row.get("rivals_checked_utc") or ""


def _verdict(row: dict | None, name: str) -> tuple[str, dict | None]:
    """(time, entry) of a row's verdict on one rival: its listing, or 'not found' at the row's check time.
    A rival that was blocked with nothing to carry gives no verdict (time "")."""
    if not row:
        return "", None
    c = next((x for x in row.get("competitors") or [] if x["competitor"] == name), None)
    if c:
        return _entry_time(c, row), c
    if name in (row.get("rivals_blocked") or []) or name in (row.get("rivals_error") or []) or name in (row.get("_skipped") or []):
        return "", None  # bot check / lookup error with nothing carried: no verdict either way
    return row.get("rivals_checked_utc") or "", None


def reconcile_with_committed(rows: list[dict]) -> list[dict]:
    """Merge this run's rows with the newest committed latest.json (3 Dec 2026 overwrite fix).

    A run queued behind another starts from older data, so its rolling-carried (and bot-check-carried)
    rival prices can be older than what the run before it committed. Per product and per rival the newer
    read wins: a listing or a 'not found' read this run beats the committed one only when it is newer.
    Then the newest config (bad_matches, competitor_urls.csv for the price guard) is applied to every
    listing, price change / back-in-stock are recomputed against the committed listing (no double drops or
    restock alerts), and row["_now"] names the rivals whose verdict was read this run (lost_matches only
    counts those)."""
    try:
        committed = {r["sku"]: r for r in json.loads((DATA / "latest.json").read_text()).get("products", [])}
    except Exception:  # noqa: BLE001
        committed = {}
    min_gap = float(CFG.get("min_undercut_eur", 0.5))
    now_utc = dt.datetime.now(dt.timezone.utc)
    names_cfg = [c["name"] for c in CFG["competitors"]]
    taken = 0
    out = []
    for r in rows:
        com = committed.get(r["sku"])
        fresh = r.get("_fresh", True)
        t_r = r.get("rivals_checked_utc") or ""
        if r.get("tf_price_cached") and com and com.get("price") is not None:
            # Toolforce page not read this run: the committed price is at least as new as the run's base
            r = {**r, "price": com["price"], "tf_in_stock": com.get("tf_in_stock")}
        names = list(dict.fromkeys(names_cfg + [c["competitor"] for c in r.get("competitors") or []]
                                   + [c["competitor"] for c in (com or {}).get("competitors") or []]))
        found, now_names, blocked, odd, errs = [], [], [], [], []
        for n in names:
            st, se = _verdict(r, n)
            ct, ce = _verdict(com, n)
            if com and ct > st:  # committed read is newer than this run's (carried / stale-base) one
                src, e = com, ce
                if e is not None and n in (com.get("rivals_blocked") or []):
                    blocked.append(n)
                if n in (com.get("rivals_implausible") or []):
                    odd.append(n)
                if e is not None and n in (com.get("rivals_error") or []):
                    errs.append(n)
            else:
                src, e = r, se
                if fresh and (st == t_r if se is None else
                              (not se.get("stale_since_utc") and se.get("checked_utc", t_r) == t_r)):
                    now_names.append(n)  # listing (or 'not found') read this run
                if n in (r.get("rivals_blocked") or []):
                    blocked.append(n)
                if n in (r.get("rivals_implausible") or []):
                    odd.append(n)
                if n in (r.get("rivals_error") or []):
                    errs.append(n)
            if e is None:
                continue
            e = {**e, "checked_utc": e.get("checked_utc") or _entry_time(e, src)}
            if n in (r.get("rivals_error") or []) and _entry_time(e, src) <= t_r and (src is com or e.get("carried")):
                # this run's lookup failed and nothing newer than the run exists: the error-carry rule applies
                # (a committed read is only as good as the one the run would have carried)
                read = _entry_time(e, src)
                if not error_carry_ok(e, read, now_utc):
                    continue
                e = {**e, "stale_since_utc": read, "checked_utc": read, "carried": "error", "change": None}
            if e.get("carried") == "error" and not error_carry_ok(e, e.get("stale_since_utc"), now_utc):
                continue  # carried over an error and now too old
            if is_bad(n, r["sku"], e.get("url")) or stale_expired(e.get("stale_since_utc"), now_utc):
                continue  # blocked since (newest config) or carried too long
            if implausible(n, r["sku"], e.get("price"), r["price"], e.get("url")):
                odd.append(n)
                continue
            e["gap"] = round(r["price"] - e["price"], 2)
            if src is r and n in now_names and e.get("price") is not None and com is not None:
                # read this run: price change and back-in-stock against the newest committed listing
                _, ce2 = _verdict(com, n)
                if ce2 is not None and ce2.get("price"):
                    e["change"] = round(e["price"] - ce2["price"], 2)
                else:
                    e["change"] = None
                e.pop("restocked_utc", None)
                if e.get("in_stock") is not False and ce2 is not None:
                    was_rs = ce2.get("restocked_utc")
                    if ce2.get("in_stock") is False:
                        e["restocked_utc"] = e["checked_utc"]
                    elif was_rs and now_utc - dt.datetime.strptime(was_rs, "%Y-%m-%dT%H:%M:%SZ").replace(
                            tzinfo=dt.timezone.utc) < dt.timedelta(hours=48):
                        e["restocked_utc"] = was_rs
            if src is com:
                taken += 1
            found.append(e)
        p = {**r, "cost_ex_vat": None}
        t_row = max(t_r, (com or {}).get("rivals_checked_utc") or "")
        nr = _row(p, found, min_gap, {}, t_row or t_r)
        if r.get("match_margin_pct") is not None and nr["cheapest"] == r.get("cheapest") and nr["cheapest_price"] == r.get("cheapest_price"):
            nr["match_margin_pct"] = r["match_margin_pct"]
        for k, v in r.items():  # anything else the run put on the row
            if k not in nr and k not in ("rivals_blocked", "rivals_implausible", "rivals_error"):
                nr[k] = v
        if blocked:
            nr["rivals_blocked"] = list(dict.fromkeys(blocked))
        if errs:
            nr["rivals_error"] = list(dict.fromkeys(errs))
        if odd:
            nr["rivals_implausible"] = list(dict.fromkeys(odd))
        nr["_now"] = now_names
        out.append(nr)
    print(f"reconcile: {len(out)} rows against committed latest.json ({len(committed)} rows); "
          f"{taken} rival listings kept from a newer committed read")
    return out


def write_outputs(rows: list[dict], reqs: dict[str, list[int]]) -> None:
    comps = CFG["competitors"]
    rows = reconcile_with_committed(rows)
    health = []
    for c in comps:
        req, err = reqs.get(c["name"], [0, 0])
        found_n = sum(1 for r in rows if any(x["competitor"] == c["name"] for x in r["competitors"]))
        rate = err / req if req else 1
        status = "down" if (req == 0 or rate >= 0.8) else ("partial" if rate >= 0.2 else "ok")
        carried = sum(1 for r in rows for x in r["competitors"] if x["competitor"] == c["name"] and x.get("stale_since_utc"))
        lookup_err = sum(1 for r in rows if c["name"] in (r.get("rivals_error") or []))
        health.append({"name": c["name"], "requests": req, "errors": err, "found": found_n, "status": status,
                       "carried": carried, "lookup_errors": lookup_err})  # carried = last good prices kept because the site sent a bot check

    now = dt.datetime.now(dt.timezone.utc)
    add_week_ago(rows, now.date())
    lost = lost_matches(rows, health, now)
    tf_oos_since(rows, now)
    for r in rows:
        r.pop("_fresh", None)
        r.pop("_now", None)
        r.pop("_skipped", None)
    out = {
        "lost_matches": lost,
        "rival_health": health,
        "updated_utc": now.strftime("%Y-%m-%dT%H:%M:%SZ"),
        # set when toolforce.ie search.php was challenged: best sellers + ranks reused from this time (UTC),
        # Toolforce prices + stock read from the product pages
        "toolforce_list_cached_since_utc": TF_LIST_CACHED_SINCE,
        "competitors": [c["name"] for c in comps],
        "summary": {
            "checked": len(rows),
            "matched": sum(1 for r in rows if r["competitors"]),
            "undercut": sum(1 for r in rows if r["undercut"]),
            "hold": sum(1 for r in rows if r.get("hold")),
            "biggest_gap_eur": max((r["gap_eur"] for r in rows if r["undercut"]), default=0),
        },
        "products": sorted(rows, key=lambda r: (not r["undercut"], -(r["gap_eur"] or -1e9))),
    }
    DATA.mkdir(parents=True, exist_ok=True)
    HIST.mkdir(parents=True, exist_ok=True)
    (DATA / "latest.json").write_text(json.dumps(out, indent=1, ensure_ascii=False))
    (HIST / f"{now:%Y-%m-%d}.json").write_text(json.dumps(out, ensure_ascii=False))
    update_trend(out)
    update_rivaltrend(out)
    print(f"Done: {out['summary']}")


def tf_oos_since(rows: list[dict], now: dt.datetime) -> None:
    """tf_oos_since_utc: when Toolforce first showed the product out of stock,
    carried across checks from the last latest.json while it stays out."""
    old = {}
    latest = DATA / "latest.json"
    if latest.exists():
        try:
            old = {r["sku"]: r.get("tf_oos_since_utc") for r in json.loads(latest.read_text()).get("products", [])}
        except Exception as e:  # noqa: BLE001
            print(f"tf_oos_since: {e}")
    stamp = now.strftime("%Y-%m-%dT%H:%M:%SZ")
    for r in rows:
        r["tf_oos_since_utc"] = (old.get(r["sku"]) or stamp) if r.get("tf_in_stock") is False else None
    n = sum(1 for r in rows if r.get("tf_in_stock") is False)
    print(f"Toolforce stock: {n} out of stock, {sum(1 for r in rows if r.get('tf_in_stock') is None)} unknown, of {len(rows)}")


LOST_MAX_DAYS = 3     # a lost match whose clean not-found repeats this long is taken as gone and dropped
LOST_MIN_MISSES = 3   # ...and only after this many clean not-found checks in a row


def lost_aged_out(prev: dict, now: dt.datetime) -> bool:
    try:
        t = dt.datetime.strptime(prev["since_utc"], "%Y-%m-%dT%H:%M:%SZ").replace(tzinfo=dt.timezone.utc)
    except (KeyError, TypeError, ValueError):
        return False
    return now - t > dt.timedelta(days=LOST_MAX_DAYS) and (prev.get("misses") or 0) + 1 >= LOST_MIN_MISSES


def lost_matches(rows: list[dict], health: list[dict], now: dt.datetime) -> list[dict]:
    """Rival prices a product had on the last check but not on this one,
    carried forward until the rival price comes back. Rivals that didn't
    respond this check are not counted. misses = checks in a row missing. An entry whose clean
    not-found repeats for over LOST_MAX_DAYS (and LOST_MIN_MISSES checks) is dropped as gone."""
    status = {h["name"]: h["status"] for h in health}
    names = set(status)
    old_rows, old_lost = {}, {}
    latest = DATA / "latest.json"
    if latest.exists():
        try:
            o = json.loads(latest.read_text())
            old_rows = {r["sku"]: {c["competitor"]: c for c in r["competitors"]} for r in o.get("products", [])}
            old_lost = {(x["sku"], x["competitor"]): x for x in o.get("lost_matches", [])}
        except Exception as e:  # noqa: BLE001
            print(f"lost_matches: {e}")
    cur = {r["sku"]: r for r in rows}
    out = {}
    cands = {(sku, n): c for sku, cs in old_rows.items() for n, c in cs.items()}
    aged: list[str] = []
    for key in set(cands) | set(old_lost):
        sku, name = key
        r = cur.get(sku)
        bad = is_bad(name, sku, cands.get(key, old_lost.get(key, {})).get("url"))
        if bad or r is None or name not in names or any(c["competitor"] == name for c in r["competitors"]):
            continue
        prev = old_lost.get(key)
        if "_now" in r and name not in r["_now"]:
            # this rival's newest verdict for the product was not read this run (rolling carry, or a newer
            # committed check won the merge): no new evidence, so no new or bumped lost match
            if prev:
                out[key] = prev
            continue
        if (status.get(name) == "down" or name in (r.get("rivals_blocked") or []) or name in (r.get("rivals_error") or [])
                or name in (r.get("rivals_implausible") or [])):
            # site down, this product's read hit a bot check, or its price was dropped as implausible:
            # not evidence the listing went
            if prev:
                out[key] = prev
            continue
        if prev and lost_aged_out(prev, now):
            # a clean not-found has repeated for over LOST_MAX_DAYS: the listing is gone from that rival,
            # stop reporting it (it comes back as a normal match if the rival lists it again)
            aged.append(f"{sku} {name} (since {prev['since_utc']}, {prev['misses'] + 1} misses)")
            continue
        c = cands.get(key) or {}
        out[key] = {"sku": sku, "name": r.get("name"), "competitor": name,
                    "last_price": c.get("price", prev and prev.get("last_price")),
                    "url": c.get("url") or (prev and prev.get("url")),
                    "since_utc": prev["since_utc"] if prev else now.isoformat(timespec="seconds").replace("+00:00", "Z"),
                    "misses": (prev["misses"] if prev else 0) + 1}
    res = sorted(out.values(), key=lambda x: x["since_utc"], reverse=True)
    print(f"lost_matches: {len(res)} ({sum(1 for x in res if x['misses'] >= 2)} for 2+ checks)")
    if aged:
        print(f"lost_matches: {len(aged)} aged out after {LOST_MAX_DAYS} days of clean not-found: " + "; ".join(sorted(aged)))
    return res


def load_history(day: dt.date) -> dict | None:
    """One daily snapshot: plaintext history/DAY.json if decrypted, else the
    .json.enc decrypted in memory (needs DATA_PASS). None if unreadable."""
    plain = HIST / f"{day:%Y-%m-%d}.json"
    try:
        if plain.exists():
            return json.loads(plain.read_text())
        enc = plain.with_name(plain.name + ".enc")
        if enc.exists() and os.environ.get("DATA_PASS"):
            import importlib.util  # noqa: PLC0415  (scraper/crypt.py, not the stdlib crypt)
            spec = importlib.util.spec_from_file_location("tf_crypt", Path(__file__).resolve().parent / "crypt.py")
            tf_crypt = importlib.util.module_from_spec(spec)
            spec.loader.exec_module(tf_crypt)
            return json.loads(tf_crypt.open_(enc.read_bytes()))
    except Exception as e:  # noqa: BLE001
        print(f"history {day}: {e}")
    return None


def add_week_ago(rows: list[dict], today: dt.date) -> None:
    """row["week_ago"] = our price and the cheapest rival from the daily
    snapshot 7 days before today, or the oldest one before today when none is
    that old yet. Products not in that snapshot get no field."""
    days = set()
    for f in list(HIST.glob("*.json")) + list(HIST.glob("*.json.enc")):
        try:
            days.add(dt.date.fromisoformat(f.name[:10]))
        except ValueError:
            pass
    days = sorted(d for d in days if d < today)
    if not days:
        return
    target = today - dt.timedelta(days=7)
    older = [d for d in days if d <= target]
    day = older[-1] if older else days[0]
    snap = load_history(day)
    if not snap:
        return
    old = {r["sku"]: r for r in snap.get("products", [])}
    n = 0
    for r in rows:
        o = old.get(r["sku"])
        if not o or o.get("price") is None:
            r.pop("week_ago", None)
            continue
        r["week_ago"] = {"date": f"{day:%Y-%m-%d}", "price": o["price"],
                         "cheapest": o.get("cheapest"), "cheapest_price": o.get("cheapest_price")}
        n += 1
    print(f"week_ago: {n} of {len(rows)} products from {day}")


def merge_parts(paths: list[str]) -> tuple[list[dict], dict[str, list[int]]]:
    """Combine shard part files: rows (one per SKU) and summed request counts."""
    global TF_LIST_CACHED_SINCE
    rows, seen, reqs = [], set(), {}
    for path in paths:
        part = json.loads(Path(path).read_text())
        if part.get("toolforce_list_cached_since_utc"):  # a shard reused the last best seller list
            TF_LIST_CACHED_SINCE = min(filter(None, [TF_LIST_CACHED_SINCE, part["toolforce_list_cached_since_utc"]]))
        print(f"{path}: shard {part.get('shard')}, {len(part['rows'])} products, "
              f"{part.get('seconds', 0) / 60:.1f} min")
        for r in part["rows"]:
            if r["sku"] in seen:
                continue  # best seller order shifted between shards' scans: keep one row
            seen.add(r["sku"])
            rows.append(r)
        for name, (q, e) in part["requests"].items():
            t = reqs.setdefault(name, [0, 0])
            t[0] += q
            t[1] += e
    # true best-seller order (search.php rank) whatever shard a row came from; unranked pins after, in config order
    rows.sort(key=lambda r: (r.get("rank") is None, r.get("rank") or 0))
    return rows, reqs


def main():
    import argparse
    ap = argparse.ArgumentParser(description="Toolforce competitor price check")
    ap.add_argument("--shard", help="K/N: check only shard K of N (0-based) and write --part")
    ap.add_argument("--part", help="shard output file (with --shard)")
    ap.add_argument("--merge", nargs="+", metavar="PART", help="combine shard part files and write the dashboard data")
    ap.add_argument("--howden", metavar="PART", help="check Howden Tools only (shard via --shard) and write PART")
    ap.add_argument("--howden-merge", nargs="+", metavar="PART", help="combine --howden parts into docs/data/howden.json")
    a = ap.parse_args()
    if a.howden_merge:
        from datetime import datetime, timezone
        items = {}
        for f in a.howden_merge:
            items.update(json.loads(Path(f).read_text()))
        (DATA / "howden.json").write_text(json.dumps({"checked_utc": datetime.now(timezone.utc).isoformat(timespec="seconds"),
                                                      "items": items}, ensure_ascii=False))
        print(f"howden.json: {sum(1 for v in items.values() if v)} of {len(items)} products found at Howden")
        return
    if a.howden:
        # Howden bans an address that asks quickly: one request every 6 s, and wait out a refusal
        global DEAD_AFTER
        DEAD_AFTER = 10**9
        HOST_DELAY["howdentools.com"] = float(os.environ.get("HOWDEN_DELAY", 6))
        os.environ["HOWDEN_LIVE"] = "1"
        CFG["competitors"] = [c for c in CFG["competitors"] if c["type"] == "howden_search"]
        k, n = shard_spec(a.shard)
        rows = check_products(collect_products(k, n))
        out = {}
        for r in rows:
            c = next((c for c in r["competitors"] if c["competitor"] == CFG["competitors"][0]["name"]
                      and not c.get("stale_since_utc")), None)  # never re-stamp a carried price as a fresh read
            out[r["sku"]] = c and {"price": c["price"], "url": c.get("url"), "title": c.get("title", ""),
                                   "in_stock": c.get("in_stock")}
        Path(a.howden).write_text(json.dumps(out, ensure_ascii=False))
        return
    if a.merge:
        write_outputs(*merge_parts(a.merge))
        return
    t0 = time.time()
    k, n = shard_spec(a.shard)
    global SHARD
    SHARD = (k, n)
    rows = check_products(collect_products(k, n))
    if ROTATED:
        print(f"Kept from earlier reads (another shard's turn this hour): {ROTATED}")
    if a.shard:
        part = Path(a.part or f"part-{k}.json")
        part.parent.mkdir(parents=True, exist_ok=True)
        part.write_text(json.dumps({"shard": f"{k}/{n}", "seconds": round(time.time() - t0),
                                    "rows": rows, "requests": comp_requests(),
                                    "toolforce_list_cached_since_utc": TF_LIST_CACHED_SINCE}, ensure_ascii=False))
        print(f"Shard {k}/{n} done: {len(rows)} products in {(time.time() - t0) / 60:.1f} min -> {part}")
        return
    write_outputs(rows, comp_requests())


def update_trend(out: dict, keep: int = 168) -> None:
    """docs/data/trend.json: per SKU, the last `keep` checks (about a week at
    hourly) of [time, our price, cheapest in-stock rival price, bestseller rank, cheapest listing].
    The cheapest listing is "<rival>|<crc32 of its URL>", so the dashboard can tell a real price move
    from a match change (same rival, different listing). Cheapest prices from a listing since put in
    config bad_matches, or under 40% of our price (the scraper's own "different item" guard), are
    blanked, so an old wrong match never shows as a price move."""
    path = DATA / "trend.json"
    try:
        trend = json.loads(path.read_text())
    except Exception:  # noqa: BLE001
        trend = {}
    t = out["updated_utc"]
    for r in out["products"]:
        pts = trend.setdefault(r["sku"], [])
        if pts and pts[-1][0] == t:
            continue
        cc = next((c for c in r["competitors"] if c["competitor"] == r.get("cheapest")), None)
        pts.append([t, r["price"], r["cheapest_price"], r.get("rank"),
                    f'{cc["competitor"]}|{zlib.crc32(_url_key(cc.get("url")).encode()):08x}' if cc else None])
        del pts[:-keep]
    bad = [(b["competitor"], norm(b["sku"]), b.get("url")) for b in CFG.get("bad_matches") or []]
    for sku, pts in trend.items():
        for q in pts:
            if q[2] is None:
                continue
            ck = q[4] if len(q) > 4 else None
            if (q[1] and q[2] < 0.4 * q[1]) or (ck and any(
                    n == norm(sku) and ck.split("|")[0] == c
                    and (not u or ck.split("|")[1] == f"{zlib.crc32(_url_key(u).encode()):08x}")
                    for c, n, u in bad)):
                q[2] = None
                if len(q) > 4:
                    q[4] = None
    live = {r["sku"] for r in out["products"]}
    trend = {k: v for k, v in trend.items() if k in live}
    path.write_text(json.dumps(trend, separators=(",", ":")))


def _rival_point(out: dict, last: dict, skus: list) -> tuple[dict, dict, dict]:
    """Per rival for one check: [cheaper than Toolforce (in stock, more than EUR 0.50 below, same rule as
    the dashboard), products in common, summed EUR gap on the cheaper ones, listings whose own price
    fell since that listing's previous reading], plus the detail {rival: [cheaper SKU indexes, in-common
    SKU indexes]} into `skus`, so the dashboard can compare the same products at two dates. `last` maps
    "<rival>|<crc32 of listing URL>" to its previous price; the updated map is returned."""
    pt, det, new = {}, {}, dict(last)
    ix = {k: n for n, k in enumerate(skus)}
    for r in out.get("products", []):
        tf, sku = r.get("price"), r.get("sku")
        if sku not in ix:
            ix[sku] = len(skus)
            skus.append(sku)
        seen = set()
        for c in r.get("competitors") or []:
            n, pr = c.get("competitor"), c.get("price")
            if not n or pr is None or (tf and pr < 0.4 * tf) or c.get("kit"):
                continue
            key = f'{n}|{zlib.crc32(_url_key(c.get("url")).encode()):08x}'
            old = last.get(key)
            v = pt.setdefault(n, [0, 0, 0.0, 0])
            if old is not None and pr < old - 0.005:
                v[3] += 1
            new[key] = pr
            g = c.get("gap")
            ch = g is not None and round(g * 100) > 50 and c.get("in_stock") is not False
            d = det.setdefault(n, [[], []])
            if n not in seen:  # a rival with two listings for one product counts once
                seen.add(n)
                v[1] += 1
                d[1].append(ix[sku])
            if ch and ix[sku] not in d[0]:
                v[0] += 1
                v[2] = round(v[2] + g, 2)
                d[0].append(ix[sku])
    return pt, det, new


def update_rivaltrend(out: dict, hourly_days: int = 8) -> None:
    """docs/data/rivaltrend.json (5 Dec): {"skus": [...], "last": {listing key: price},
    "pts": [[time, {rival: [cheaper, in common, gap sum, cuts]}, detail or 0]]}. Every check for the last
    `hourly_days`, then the day's last check. Detail (which SKUs, see _rival_point) is kept only on each
    day's last check. Backfilled from the daily snapshots on 5 Dec, so it starts 30 Nov."""
    path = DATA / "rivaltrend.json"
    try:
        rt = json.loads(path.read_text())
    except Exception:  # noqa: BLE001
        rt = {}
    rt.setdefault("pts", []); rt.setdefault("last", {}); rt.setdefault("skus", [])
    t = out["updated_utc"]
    if rt["pts"] and rt["pts"][-1][0] == t:
        return
    pt, det, rt["last"] = _rival_point(out, rt["last"], rt["skus"])
    rt["pts"].append([t, pt, det])

    def ts(x):
        try:
            return dt.datetime.fromisoformat(x[0].replace("Z", "+00:00")).replace(tzinfo=None)
        except Exception:  # noqa: BLE001
            pass
        try:
            return dt.datetime.strptime(re.sub(r" (GMT|IST|UTC).*$", "", x[0]), "%a %Y-%m-%d %I:%M %p")
        except Exception:  # noqa: BLE001
            return None
    now = ts(rt["pts"][-1])
    keep, days = [], set()
    for x in reversed(rt["pts"]):
        d = ts(x)
        day = d.date() if d else None
        last_of_day = day not in days
        days.add(day)
        if not last_of_day:
            x[2] = 0
        if d is None or now is None or (now - d).days < hourly_days or last_of_day:
            keep.append(x)
    rt["pts"] = list(reversed(keep))[-2000:]
    path.write_text(json.dumps(rt, separators=(",", ":")))

if __name__ == "__main__":
    main()

"""
Thin descriptions: toolforce.ie products whose description is missing or short,
so the web admin can fix them, best sellers first.

1. Product list = toolforce.ie product sitemap (xmlsitemap.php?type=products&page=N).
2. Product data (name, SKU, brand, price, URL, description HTML) comes from the
   store's own Storefront GraphQL API, 50 products per request (the read-only
   token every toolforce.ie page embeds as storefrontApiToken). That is ~270
   requests instead of ~13,000 product pages.
   Products in the sitemap that GraphQL did not return are read from their product
   page (JSON-LD + the Description tab), at most --max-pages per run; results are
   cached in the previous descaudit.json so the rest are done on later runs.
   If GraphQL is down altogether, the whole audit falls back to product pages in
   batches (oldest-checked first, --minutes budget), again cached between runs.
3. Words = words in the description text (HTML stripped). Issues:
   missing (0 words), same_as_title (the description is just the product name),
   thin (under --thin words, default 50).
4. Best-seller rank = the rank in the price check data (docs/data/latest.json[.enc])
   where the SKU matches. Writes docs/data/descaudit.json (encrypt with
   scraper/crypt.py before committing; never commit the plaintext).

  python scraper/descaudit.py --out docs/data/descaudit.json
  python scraper/descaudit.py --limit-pages 3      quick test (150 products)

toolforce.ie (Cloudflare in front of BigCommerce) answers many requests with a fast
502; every request is retried with backoff, one request at a time.
"""
from __future__ import annotations

import argparse
import datetime as dt
import html
import importlib.util
import json
import os
import random
import re
import sys
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from urllib.parse import unquote

import requests
from bs4 import BeautifulSoup

ROOT = Path(__file__).resolve().parent.parent
DATA = ROOT / "docs" / "data"
SITE = "https://toolforce.ie"
GQL = "https://www.toolforce.ie/graphql"   # toolforce.ie/graphql 502s; www answers
UA = ("Mozilla/5.0 (compatible; ToolforceDescAudit/1.0; "
      "+https://tfteamreports.github.io)")
S = requests.Session()
S.headers.update({"User-Agent": UA, "Accept-Language": "en-IE,en;q=0.9"})
STATS = {"requests": 0, "retries": 0, "failed": 0, "consec_failed": 0}


def _crypt():
    spec = importlib.util.spec_from_file_location("tfcrypt", Path(__file__).with_name("crypt.py"))
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


def load_json(name: str):
    """docs/data/<name> plaintext if present, else decrypt <name>.enc in memory."""
    p = DATA / name
    if p.exists():
        return json.loads(p.read_text())
    e = DATA / (name + ".enc")
    if e.exists() and os.environ.get("DATA_PASS"):
        return json.loads(_crypt().open_(e.read_bytes()))
    return None


def fetch(url: str, method: str = "GET", tries: int = 10, timeout: int = 60, **kw):
    """One request with retries: toolforce.ie often answers 502/5xx for a moment."""
    for i in range(tries):
        STATS["requests"] += 1
        try:
            r = S.request(method, url, timeout=timeout, **kw)
            if r.status_code == 404:
                return r
            if r.status_code < 400:
                STATS["consec_failed"] = 0
                return r
        except requests.RequestException:
            pass
        STATS["retries"] += 1
        time.sleep(min(3 * 2 ** i, 60) * random.uniform(1.0, 1.3))   # back off on 5xx: 3, 6, 12, 24, 48, 60 s
    STATS["failed"] += 1
    STATS["consec_failed"] += 1
    return None


# ------------------------------------------------------------- text helpers
def words(t: str) -> int:
    return len(re.findall(r"[A-Za-z0-9\u00c0-\u024f][\w'\u2019./-]*", t or ""))


def html_text(h: str) -> str:
    if not h:
        return ""
    s = BeautifulSoup(h, "html.parser")
    for x in s(["script", "style", "noscript"]):
        x.decompose()
    # keep line breaks between blocks (bullets, paragraphs) so sentences split there
    lines = (re.sub(r"[ \t\r\f\v\xa0]+", " ", x).strip() for x in s.get_text("\n").split("\n"))
    return "\n".join(x for x in lines if x)


def _norm(t: str) -> str:
    return re.sub(r"[^a-z0-9]+", " ", (t or "").lower()).strip()


# Toolforce's standard shop paragraph sits inside most descriptions ("Here at Toolforce ...
# Order today for Fast Dispatch ... Leading Brands Milwaukee, DeWalt ... info@toolforce.ie").
# It is not product copy, so it is cut before counting, as is the product name itself.
BLOCK_START = re.compile(r"(?:\b(?:toolforce)\s+)?(?:here at toolforce|place your order today|order today for fast dispatch|"
                         r"we deliver to you using|when you shop with toolforce)", re.I)
BLOCK_END = re.compile(r"info@toolforce\.ie\.?", re.I)
SHOP = re.compile(r"toolforce|check out our (?:wide )?range|free delivery|days for delivery|fast dispatch|"
                  r"shipping partner|leading outlet|100% secure|customer service|in good hands|direct shipment|"
                  r"sep[ae]rate warehouse|allow up to \d+|leading brands|browse through thousands|any further assistance", re.I)
SENT = re.compile(r"(?<=[.!?])\s+|\s*\n\s*")
INLINE = re.compile(r"check out our (?:wide |full )?range of[^.]{0,300}(?:\.|$)|extend the guarantee[^.\n]*(?:\.|$)|please allow up to \d+ (?:working )?days for delivery[^.\n]*\.?|"
                    r"part (?:number|no\.?)\s*:?\s*\S+", re.I)


def cut_block(t: str) -> str:
    """Remove the shop paragraph(s): from a start phrase through info@toolforce.ie (or the end)."""
    while True:
        m = BLOCK_START.search(t)
        if not m:
            return t
        e = BLOCK_END.search(t, m.end())
        t = (t[:m.start()] + " " + (t[e.end():] if e else "")).strip()


def sentences(t: str, name: str) -> list[str]:
    """Description split into sentences, shop boilerplate dropped, product name as {N}."""
    t = INLINE.sub("\n", cut_block(t))
    if name:
        t = re.sub(re.escape(name.strip()), " {N} ", t, flags=re.I)
    return [x.strip() for x in SENT.split(t) if x.strip() and not SHOP.search(x)]


def content_text(sents: list[str], common: set[str], name: str = "") -> str:
    """Own copy (boilerplate dropped). The product name counts as no words ({N} -> space),
    unless `name` is given (the dashboard preview shows it back in place)."""
    keep = [x for x in sents if x not in common]
    return re.sub(r"\s+", " ", " ".join(keep).replace("{N}", f" {name} " if name else " ")).strip()


TEXT_CAP = 600   # chars of own copy kept per flagged product for the dashboard preview


def preview(t: str) -> str:
    t = re.sub(r"\s+", " ", t or "").strip()
    if len(t) <= TEXT_CAP:
        return t
    cut = t[:TEXT_CAP].rsplit(" ", 1)[0]
    return cut.rstrip(" ,;:-") + "\u2026"


def issue_of(raw: str, content: str, name: str, thin: int) -> tuple[int, str | None]:
    """(content words, issue). missing = no product copy at all (empty, or only the shop
    paragraph); same_as_title = only the product name (+ at most 3 words); thin = < thin words."""
    w = words(content)
    if w == 0:
        rest = _norm(cut_block(raw))
        return 0, ("same_as_title" if rest and set(rest.split()) <= set(_norm(name).split()) | {"toolforce"} else "missing")
    nw = set(_norm(name).split())
    if w <= 3 or (sum(x not in nw for x in _norm(content).split()) <= 3 and _norm(name)[:30] in _norm(raw)):
        return w, "same_as_title"
    return w, ("thin" if w < thin else None)


def path_of(url: str) -> str:
    return "/" + re.sub(r"^https?://[^/]+/?", "", url or "").strip("/") + "/"


# ------------------------------------------------------------- sitemap
def sitemap_urls() -> list[str]:
    idx = fetch(f"{SITE}/xmlsitemap.php")
    pages = re.findall(r"<loc>([^<]*type=products[^<]*)</loc>", idx.text) if idx else []
    pages = [html.unescape(p) for p in pages] or [f"{SITE}/xmlsitemap.php?type=products&page=1"]
    urls = []
    for p in pages:
        r = fetch(p, timeout=120)
        if r is None:
            print(f"  !! sitemap page failed: {p}")
            continue
        urls += [html.unescape(u).strip() for u in re.findall(r"<loc>([^<]+)</loc>", r.text)]
        time.sleep(1)
    return list(dict.fromkeys(urls))


# ------------------------------------------------------------- GraphQL
Q = """query($a:String){ site { products(first: 50, after: $a) {
  pageInfo { hasNextPage endCursor }
  edges { node { entityId name sku path brand { name } prices { price { value } } description images(first: 2) { edges { node { url(width: 50) } } } } } } } }"""


STORE = {"hash": None}   # BigCommerce store hash (cdn11.bigcommerce.com/s-<hash>/), for admin edit links


def storefront_token(urls: list[str]) -> str | None:
    """Product pages embed it (the home page does not)."""
    for u in (urls[:5] or []) + [f"{SITE}/"]:
        r = fetch(u, tries=4)
        h = re.search(r"bigcommerce\.com/s-(\w+)/", r.text) if r else None
        if h and not STORE["hash"]:
            STORE["hash"] = h.group(1)
        m = re.search(r"storefrontApiToken:\s*'([^']+)'", r.text) if r else None
        if m:
            return m.group(1)
    return None


def graphql_products(urls: list[str], cursor: str | None, deadline: float,
                     limit_pages: int | None = None) -> tuple[list[dict] | None, str | None]:
    """Products from the Storefront GraphQL API, starting after `cursor`.
    Returns (products, next_cursor): next_cursor is None when the catalogue was read to
    the end, else where the next run carries on (time budget or the API gave up)."""
    tok = storefront_token(urls)
    if not tok:
        print("  !! no storefront token on the product pages")
        return None, cursor
    h = {"Authorization": "Bearer " + tok, "Content-Type": "application/json",
         "Origin": SITE, "Referer": SITE + "/"}
    out, cur, n = [], cursor, 0
    while True:
        if time.time() > deadline:
            print(f"  time budget reached after {n} GraphQL pages; next run carries on")
            return out, cur
        r = fetch(GQL, "POST", tries=7, json={"query": Q, "variables": {"a": cur}}, headers=h)
        if r is None:
            print(f"  !! GraphQL page {n + 1} failed after retries; next run carries on")
            return (out or None), cur
        try:
            d = r.json()["data"]["site"]["products"]
        except Exception:
            print(f"  !! GraphQL page {n + 1} bad answer: {r.text[:200]}")
            return (out or None), cur
        for e in d["edges"]:
            p = e["node"]
            desc = html_text(p.get("description") or "")
            out.append({"id": p["entityId"], "name": (p.get("name") or "").strip(),
                        "sku": (p.get("sku") or "").strip(),
                        "brand": ((p.get("brand") or {}).get("name") or "").strip(),
                        "price": ((p.get("prices") or {}).get("price") or {}).get("value"),
                        "url": SITE + (p.get("path") or "/"), "desc": desc,
                        "imgs": len(((p.get("images") or {}).get("edges")) or [])})   # 0, 1 or 2 (2 = enough)
        n += 1
        if n % 20 == 0:
            print(f"  GraphQL {n} pages, {len(out)} products, {STATS['retries']} retries")
        if not d["pageInfo"]["hasNextPage"]:
            return out, None
        cur = d["pageInfo"]["endCursor"]
        if limit_pages and n >= limit_pages:
            return out, cur
        time.sleep(random.uniform(1.0, 1.5))   # >=1 s between requests


# ------------------------------------------------------------- product page fallback
def page_product(url: str) -> dict | None:
    r = fetch(url, tries=6)
    if r is None or r.status_code == 404:
        return None
    s = BeautifulSoup(r.text, "html.parser")
    ld = {}
    for t in s.select('script[type="application/ld+json"]'):
        try:
            d = json.loads(t.string or "")
        except Exception:
            continue
        for x in (d if isinstance(d, list) else [d]):
            if isinstance(x, dict) and x.get("@type") == "Product":
                ld = x
    if not ld:
        return None
    if not STORE["hash"]:
        h = re.search(r"bigcommerce\.com/s-(\w+)/", r.text)
        STORE["hash"] = h.group(1) if h else None
    pid = s.select_one('input[name="product_id"]')
    art = s.select_one("article.productView-description--old .ac-panel") or \
        s.select_one("article.productView-description--old") or s.select_one("#tab-description")
    if art is not None:
        desc = html_text(str(art))
        desc = re.sub(r"^Description\s+", "", desc) if art.name == "article" else desc
    else:
        desc = html_text(unquote(ld.get("description") or ""))
    offers = ld.get("offers") or {}
    if isinstance(offers, list):
        offers = offers[0] if offers else {}
    try:
        price = float(offers.get("price"))
    except (TypeError, ValueError):
        price = None
    return {"id": int(pid["value"]) if pid and str(pid.get("value", "")).isdigit() else None, "name": (ld.get("name") or "").strip(), "sku": str(ld.get("sku") or "").strip(),
            "brand": ((ld.get("brand") or {}).get("name") or "").strip(), "price": price,
            "url": url, "desc": desc}


def pages_batch(urls: list[str], budget_s: float, workers: int = 2) -> dict[str, dict]:
    """Read product pages until the time budget runs out (small concurrency)."""
    got, t0 = {}, time.time()

    def one(u):
        if time.time() - t0 > budget_s or STATS["consec_failed"] >= 5:   # site keeps failing: stop, don't hammer
            return u, None, False
        time.sleep(random.uniform(1.0, 1.5))
        return u, page_product(u), True

    with ThreadPoolExecutor(workers) as ex:
        for i, (u, p, tried) in enumerate(ex.map(one, urls), 1):
            if tried:
                got[u] = p
            if i % 200 == 0:
                print(f"  pages {i}/{len(urls)}, {time.time() - t0:.0f}s")
    return got


# ------------------------------------------------------------- main
def main():
    ap = argparse.ArgumentParser(description="Toolforce thin descriptions audit")
    ap.add_argument("--out", default=str(DATA / "descaudit.json"))
    ap.add_argument("--thin", type=int, default=50, help="thin = fewer words than this")
    ap.add_argument("--limit-pages", type=int, default=None, help="GraphQL pages (test)")
    ap.add_argument("--max-pages", type=int, default=400, help="product pages read per run for gaps")
    ap.add_argument("--minutes", type=float, default=38, help="time budget for this run (carries on next run)")
    ap.add_argument("--restart", action="store_true", help="ignore the saved GraphQL cursor")
    ap.add_argument("--no-graphql", action="store_true", help="test the page fallback")
    a = ap.parse_args()
    t0 = time.time()
    now = dt.datetime.now(dt.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")

    prev = load_json(Path(a.out).name) or {}
    cache = {path_of(c["url"]): c for c in prev.get("cache", []) if "issue" in c}   # url path -> product record

    print("Reading the product sitemap")
    urls = sitemap_urls()
    print(f"  {len(urls)} product URLs")

    deadline = t0 + a.minutes * 60
    cursor = None if a.restart else prev.get("gql_cursor")
    if cursor:
        print("  GraphQL carrying on where the last run stopped")
    prods, next_cursor = (None, cursor) if a.no_graphql else graphql_products(urls, cursor, deadline, a.limit_pages)
    source = "graphql"
    if prods:
        print(f"  GraphQL: {len(prods)} products in {time.time() - t0:.0f}s")
        for p in prods:
            p["checked"] = now
            cache[path_of(p["url"])] = p
        seen = {path_of(p["url"]) for p in prods}
        todo = [u for u in urls if path_of(u) not in seen and path_of(u) not in cache]
        todo = todo[:a.max_pages] if not (a.limit_pages or next_cursor) else []   # gaps only after a full pass
    else:
        source = "pages"
        print("  GraphQL unavailable: reading product pages (cached between runs)")
        todo = sorted(urls, key=lambda u: (cache.get(path_of(u)) or {}).get("checked", ""))
    if todo:
        budget = max(60.0, deadline - time.time())
        print(f"  reading {len(todo)} product pages (budget {budget / 60:.0f} min)")
        for u, p in pages_batch(todo, budget).items():
            if p:
                p["checked"] = now
                cache[path_of(u)] = p

    live = {path_of(u) for u in urls}
    if a.limit_pages:   # test: only what we read now
        live = {path_of(p["url"]) for p in prods or []}
    recs = [cache[k] for k in live if k in cache]
    if not urls and prods:   # sitemap down: trust GraphQL's list
        recs = prods

    # best-seller rank from the price check data
    latest = load_json("latest.json") or {}
    rank, rank_url = {}, {}
    for p in latest.get("products", []):
        if p.get("rank"):
            rank[(p.get("sku") or "").strip().upper()] = p["rank"]
            rank_url[path_of(p.get("url") or "")] = p["rank"]

    # sentences that repeat across the catalogue (other templated shop text) are not product copy
    fresh = [p for p in recs if "issue" not in p]
    for p in fresh:
        p["_s"] = sentences(p["desc"], p["name"])
    common: set[str] = set()
    if len(fresh) >= 1000:
        cnt: dict[str, int] = {}
        for p in fresh:
            for x in set(p["_s"]):
                cnt[x] = cnt.get(x, 0) + 1
        lim = max(50, int(len(fresh) * 0.015))
        common = {x for x, n in cnt.items() if n >= lim}
        print(f"  {len(common)} sentences repeat on {lim}+ products, not counted")
    for p in fresh:
        c = content_text(p.pop("_s"), common)
        p["words"], p["issue"] = issue_of(p["desc"], c, p["name"], a.thin)
        p["raw_words"] = words(p["desc"])
        p["excerpt"] = re.sub(r"\s+", " ", c)[:160]
        p["text"] = preview(content_text(sentences(p["desc"], p["name"]), common, p["name"]))

    items, counts = [], {"missing": 0, "thin": 0, "same_as_title": 0}
    for p in recs:
        iss = p["issue"]
        if not iss:
            continue
        counts[iss] += 1
        rk = rank.get(p["sku"].upper()) or rank_url.get(path_of(p["url"]))
        items.append({"id": p.get("id"), "name": p["name"], "sku": p["sku"], "brand": p["brand"], "price": p["price"],
                      "url": p["url"], "words": p["words"], "raw_words": p.get("raw_words"),
                      "issue": iss, "rank": rk, "excerpt": p.get("excerpt", ""),
                      "text": p.get("text", p.get("excerpt", ""))})
    items.sort(key=lambda i: (i["rank"] is None, i["rank"] or 0, -(i.get("price") or 0), i["words"], i["name"].lower()))  # best sellers, then highest price
    # Few photos (user 6 Dec): best sellers with one photo or none, plus any product with no photo
    if any(p.get("imgs") is not None for p in recs):
        photos = []
        for p in recs:
            n = p.get("imgs")
            if n is None or n > 1:
                continue
            rk = rank.get(p["sku"].upper()) or rank_url.get(path_of(p["url"]))
            if n == 0 or rk:
                photos.append({"id": p.get("id"), "name": p["name"], "sku": p["sku"], "brand": p["brand"], "price": p["price"],
                               "url": p["url"], "words": p.get("words", 0), "imgs": n, "issue": "photos", "rank": rk})
        photos.sort(key=lambda i: (i["rank"] is None, i["rank"] or 0, i["imgs"], -(i.get("price") or 0)))
    else:
        photos = prev.get("photos", [])   # page fallback has no photo counts: keep last week's
    cov = len(recs)
    out = {
        "updated_utc": now,
        "source": source,
        "gql_cursor": next_cursor if source == "graphql" else None,
        "complete": source == "graphql" and next_cursor is None,
        "thin_words": a.thin,
        "store_hash": STORE["hash"] or prev.get("store_hash"),   # admin edit link: store-<hash>.mybigcommerce.com/manage/products/edit/<id>
        "text_chars": TEXT_CAP,
        "counting": "description words, not counting the product name or Toolforce's standard delivery/brands paragraph",
        "total_products": len(urls) or cov,
        "checked_products": cov,
        "thin_total": len(items),
        "counts": counts,
        "ranked_thin": sum(i["rank"] is not None for i in items),
        "items": items,
        "photos": photos,
        "rival_copy": prev.get("rival_copy", {}), "rival_copy_utc": prev.get("rival_copy_utc"),   # refreshed by rivalcopy.py
        # compact cache so the page fallback can work in batches across runs
        "cache": [] if (source == "graphql" and next_cursor is None) else [{"id": c.get("id"), "name": c["name"], "sku": c["sku"], "brand": c["brand"],
                   "price": c["price"], "url": c["url"],
                   "words": c["words"], "raw_words": c.get("raw_words"), "issue": c["issue"],
                   "excerpt": c.get("excerpt", ""), "text": c.get("text", ""), "desc": "", "imgs": c.get("imgs"),
                   "checked": c.get("checked", now)} for c in recs],
        "stats": {**STATS, "seconds": round(time.time() - t0)},
    }
    Path(a.out).write_text(json.dumps(out, ensure_ascii=False, separators=(",", ":")))
    print(f"Done in {time.time() - t0:.0f}s: {cov} of {len(urls)} products checked, "
          f"{len(items)} thin ({counts}), {out['ranked_thin']} are best sellers; "
          f"{STATS['requests']} requests, {STATS['retries']} retries, {STATS['failed']} failed")


if __name__ == "__main__":
    main()

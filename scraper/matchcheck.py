"""Match check (6 Dec 2026, user): is each rival listing really the same product as Toolforce's?

For every matched rival listing in latest.json, read the rival page and Toolforce's own page and compare
what each states about the product: the model number, batteries (count x Ah), charger, case and pack size,
110V vs 230V. Only the product's own text is read (page title, H1, the Product JSON-LD and the description
block), never the whole page, so related products and menus don't count.

Verdict per listing:
  v=1  verified: the model number is on the rival page and every stated detail agrees (r lists them)
  x    a clear conflict (different batteries, 110V vs 230V, a different pack size, bare vs kit)
  q    unclear: something Toolforce states that the rival page doesn't (or a different case)
Only flags and short labels are stored, never rival text.

Writes docs/data/matchcheck.json {"utc": ..., "m": {SKU: {"<rival>|<url key>": {"v", "r", "x", "q"}}}}.
run.py reads it: v=1 marks the listing Verified (beside hand-checked pages and user-confirmed matches).
A page that can't be read keeps last run's verdict.
"""
import concurrent.futures as cf
import datetime as dt
import html
import json
import re
import sys
import time
import urllib.parse
from pathlib import Path

import requests
from bs4 import BeautifulSoup

DATA = Path(__file__).resolve().parent.parent / "docs" / "data"
UA = {"User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) "
                    "Chrome/124 Safari/537.36", "Accept-Language": "en-IE,en;q=0.9"}
SKIP = re.compile(r"review|shipping|delivery|related|footer|header|meta|collection|category|brand|"
                  r"menu|nav|cart|search|seo|aria|status|tab-title|upsell|recent", re.I)


def norm(s):
    return re.sub(r"[^A-Z0-9]", "", (s or "").upper())


def url_key(u):
    u = re.sub(r"^https?://(www\.)?", "", (u or "").strip().lower())
    return u.split("?")[0].split("#")[0].rstrip("/")


def product_text(h: str) -> str:
    """Title, H1, Product JSON-LD name + description and the description block, as one string."""
    parts = []
    for m in re.finditer(r"(?is)<script[^>]*application/ld\+json[^>]*>(.*?)</script>", h):
        try:
            st = [json.loads(m.group(1).strip())]
        except Exception:
            continue
        while st:
            x = st.pop()
            if isinstance(x, list):
                st += x
            elif isinstance(x, dict):
                t = x.get("@type")
                if t == "Product" or (isinstance(t, list) and "Product" in t):
                    for k in ("name", "description", "sku", "mpn"):
                        if isinstance(x.get(k), str):
                            parts.append(BeautifulSoup(html.unescape(x[k]), "html.parser").get_text(" "))
                st += [v for k, v in x.items() if isinstance(v, (dict, list)) and k not in ("isRelatedTo", "isSimilarTo")]
    s = BeautifulSoup(h, "html.parser")
    for t in s(["script", "style", "noscript"]):
        t.decompose()
    if s.title:
        parts.append(s.title.get_text(" "))
    for h1 in s.find_all("h1")[:2]:
        parts.append(h1.get_text(" "))
    best = ""
    for el in s.find_all(attrs={"class": re.compile("descr|product-details|specification", re.I)}) + \
            s.find_all(id=re.compile("descr|specification", re.I)):
        tag = " ".join(el.get("class") or []) + " " + (el.get("id") or "")
        if SKIP.search(tag):
            continue
        t = el.get_text(" ", strip=True)
        if len(t) <= 12000 and len(t) > len(best):
            best = t
    parts.append(best)
    t = " ".join(parts)
    if t.count("%20") > 5:  # BigCommerce (Toolforce) keeps part of the description URL-encoded
        t = html.unescape(urllib.parse.unquote(t))
    return re.sub(r"\s+", " ", t)


BATT = re.compile(r"\b(\d)\s*[x\u00d7]\s*(?:[A-Za-z0-9&+-]+\s+){0,4}?(\d{1,2}(?:\.\d)?)\s*ah\b", re.I)
BARE = re.compile(r"\b(body only|bare(?: unit| tool)?|tool only|naked|skin only|batteries? (?:and charger )?not included|"
                  r"supplied without batter|no batter(?:y|ies))\b", re.I)
CHG = re.compile(r"\bcharger\b", re.I)
NOCHG = re.compile(r"\b(no charger|charger not included|without (?:a )?charger)\b", re.I)
CASES = [("TSTAK", r"t\s*-?\s*stak"), ("Packout", r"pack\s*out"), ("Makpac", r"mak\s*pac|mac\s*pa[ck]k?"),
         ("L-Boxx", r"l\s*-?\s*boxx"), ("Systainer", r"systainer"), ("Bag", r"\b(?:tool|kit|carry)?\s*bag\b"),
         ("Kitbox", r"kit\s*-?\s*box")]
V110 = re.compile(r"\b110\s*v\b", re.I)
V230 = re.compile(r"\b2[234]0\s*v\b", re.I)
PACK = re.compile(r"\b(?:pack|box|set|pk) of (\d{1,4})\b|\b(\d{1,4})\s*-?\s*(?:pk|pack|pcs?|piece)\b", re.I)
BARE_SKU = re.compile(r"^(DC[A-Z]\d{3,4}[A-Z]?NT?(-XJ|-GB|-XE)?|M1[28][A-Z0-9]+-0X?\d?|[A-Z]{2,4}\d{3,4}[A-Z]?ZJ?)$", re.I)
REGION = re.compile(r"(GB|XJ|XE|LX|QW|QS|GB1|UK|IE|EU|SET|KIT)$")


def facts(text: str, title: str = "") -> dict:
    b = {(int(n), float(a)) for n, a in BATT.findall(text) if 1 <= int(n) <= 6}
    cases = {nm for nm, rx in CASES if re.search(rx, title or text[:600], re.I)}
    pk = PACK.search(title or "")
    return {
        "batt": b,
        "bare": bool(BARE.search(title or "")) or (bool(BARE.search(text)) and not b),
        "chg": bool(CHG.search(text)) and not NOCHG.search(text),
        "case": cases,
        "v110": bool(V110.search(title or text[:600])), "v230": bool(V230.search(title or text[:600])),
        "pack": int(pk.group(1) or pk.group(2)) if pk else None,
    }


def model_hit(sku: str, text: str) -> bool:
    n, t = norm(sku), norm(text)
    if len(n) < 4:
        return False
    if n in t:
        return True
    base = REGION.sub("", n)
    return len(base) >= 5 and base != n and base in t


def judge(sku: str, tf_text: str, tf_title: str, rv_text: str, rv_title: str) -> dict:
    A, B = facts(tf_text, tf_title), facts(rv_text, rv_title)
    if BARE_SKU.search(sku or ""):  # the part number says body only (DeWalt ...N/NT, Milwaukee -0/-0X, Makita Z/ZJ)
        A["batt"], A["bare"] = set(), True
    r, x, q = [], [], []
    if model_hit(sku, rv_text):
        r.append("Model")
    else:
        q.append("Model number not on page")
    if A["v110"] != B["v110"] and (A["v110"] or B["v110"]) and (A["v230"] or B["v230"]):
        x.append("110V vs 230V")
    if A["pack"] and B["pack"] and A["pack"] != B["pack"]:
        q.append(f"Page says {B['pack']}, Toolforce {A['pack']}")
    elif A["pack"] and A["pack"] == B["pack"] and A["pack"] > 1:
        r.append(f"{A['pack']}-piece" if re.search(r"piece|pcs?", tf_title or "", re.I) else f"Pack of {A['pack']}")
    if A["batt"]:
        main = max(A["batt"])
        if B["batt"]:
            # FlexVolt packs carry two ratings (6Ah at 18V = 2Ah at 54V): treat x3 as the same pack
            same = {(n, a) for n, a in B["batt"]} | {(n, a * 3) for n, a in B["batt"]} | {(n, a / 3) for n, a in B["batt"]}
            if A["batt"] & same:
                m = max(A["batt"] & same)
                r.append(f"{m[0]}\u00d7{m[1]:g}Ah")
            else:  # never a conflict on its own: page text often lists other packs (compatibility, offers)
                bm = max(B["batt"])
                q.append(f"Page says {bm[0]}\u00d7{bm[1]:g}Ah, Toolforce {main[0]}\u00d7{main[1]:g}Ah")
        elif B["bare"] and BARE.search(rv_title or "") and not BARE.search(tf_title or ""):
            x.append("Bare unit")
        else:
            q.append("Batteries not stated")
        if A["chg"] and B["chg"]:
            r.append("Charger")  # a label only: many rival pages don't list the charger
    elif A["bare"]:
        if B["batt"] and B["bare"] is False and BARE.search(rv_title or "") is None and len(B["batt"]) == 1 \
                and re.search(r"\b(kit|supplied with|includes?|c/w|complete with)\b", rv_text, re.I):
            b = max(B["batt"])
            x.append(f"Includes {b[0]}\u00d7{b[1]:g}Ah")
        elif B["bare"]:
            r.append("Bare unit")
    if A["case"]:
        if A["case"] & B["case"]:
            r.append(sorted(A["case"] & B["case"])[0])
        elif B["case"]:
            q.append(f"{sorted(B['case'])[0]}, not {sorted(A['case'])[0]}")
        else:
            q.append("Case not stated")
    return {"v": 1 if ("Model" in r and not x and not q) else 0, "r": r, "x": "; ".join(x), "q": "; ".join(q)}


SESSION = requests.Session()
LAST: dict[str, float] = {}


def fetch(u: str):
    host = url_key(u).split("/")[0]
    for _ in range(2):
        try:
            wait = LAST.get(host, 0) + 1.0 - time.time()
            if wait > 0:
                time.sleep(wait)
            LAST[host] = time.time()
            r = SESSION.get(u, headers=UA, timeout=25)
            if r.status_code == 404:
                return None
            if r.status_code < 400 and len(r.text) > 2000:
                return r.text
        except Exception:
            pass
        time.sleep(2)
    return None


def page(u: str):
    h = fetch(u)
    if not h:
        return None
    s = BeautifulSoup(h, "html.parser")
    h1 = s.find("h1")
    title = (h1.get_text(" ", strip=True) if h1 else "") or (s.title.get_text(" ", strip=True) if s.title else "")
    return product_text(h), title


def main():
    lim = int(sys.argv[1]) if len(sys.argv) > 1 else 0
    latest = json.loads((DATA / "latest.json").read_text())
    try:
        old = json.loads((DATA / "matchcheck.json").read_text()).get("m", {})
    except Exception:
        old = {}
    prods = [p for p in latest["products"] if p.get("competitors") and p.get("url")]
    if lim:
        prods = prods[:lim]
    jobs = {p["url"] for p in prods} | {c["url"] for p in prods for c in p["competitors"] if c.get("url")}
    print(f"Reading {len(jobs)} pages for {len(prods)} products")
    # one worker per host keeps each site at about one request a second
    by_host: dict[str, list] = {}
    for u in jobs:
        by_host.setdefault(url_key(u).split("/")[0], []).append(u)
    got: dict[str, tuple] = {}

    def run_host(us):
        for u in us:
            got[u] = page(u)
    t0 = time.time()
    with cf.ThreadPoolExecutor(min(24, len(by_host) or 1)) as ex:
        list(ex.map(run_host, by_host.values()))
    print(f"Pages read in {time.time() - t0:.0f}s; unread {sum(1 for v in got.values() if v is None)}")
    out, n, nv = {}, 0, 0
    for p in prods:
        tf = got.get(p["url"])
        sku = p["sku"]
        for c in p["competitors"]:
            if not c.get("url"):
                continue
            k = f'{c["competitor"]}|{url_key(c["url"])}'
            rv = got.get(c["url"])
            if tf and rv:
                res = judge(sku, tf[0], tf[1] or p.get("name", ""), rv[0], rv[1] or c.get("title", ""))
                res["t"] = norm(c.get("title"))
                res["d"] = dt.date.today().isoformat()  # when it was checked (popup: "Checked automatically 6 Dec")  # run.py sends the listing back to review if its title changes
            else:
                res = (old.get(sku) or {}).get(k)
            if res:
                out.setdefault(sku, {})[k] = res
                n += 1
                nv += res["v"]
    (DATA / "matchcheck.json").write_text(json.dumps(
        {"utc": dt.datetime.now(dt.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"), "m": out},
        ensure_ascii=False, separators=(",", ":")))
    xs = sum(1 for s in out.values() for v in s.values() if v["x"])
    print(f"Done: {n} listings judged, {nv} verified, {xs} conflicts, {n - nv - xs} unclear")


if __name__ == "__main__":
    main()

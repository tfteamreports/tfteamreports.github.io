"""How rivals describe Toolforce's thin best sellers.

For each Thin descriptions item that is in the price check (has a best-seller rank or is
pinned), read each matched rival page (URL from latest.json) and count the words in its
product description: the Product JSON-LD description or the page's description block,
whichever is longer (brand blurbs, reviews and delivery text skipped).
Only the count and the link are kept, never the rival's text.

Writes "rival_copy" {SKU: [{"c": rival, "u": url, "w": words}, ...] longest first} and
"rival_copy_utc" into docs/data/descaudit.json (plaintext; the workflow encrypts it).
A page that can't be read keeps last week's count.
"""
import concurrent.futures as cf
import datetime as dt
import html
import json
import re
import sys
from pathlib import Path

import requests
from bs4 import BeautifulSoup

sys.path.insert(0, str(Path(__file__).parent))
from descaudit import load_json, DATA  # noqa: E402

UA = {"User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) "
                    "Chrome/124 Safari/537.36", "Accept-Language": "en-IE,en;q=0.9"}
SKIP = re.compile(r"review|shipping|delivery|related|footer|header|meta|short|collection|category|brand|"
                  r"menu|nav|cart|search|seo|aria|status|title|tab-title", re.I)


def nwords(t: str) -> int:
    return len(re.findall(r"[A-Za-z0-9\u00c0-\u024f][\w'\u2019./-]*", t or ""))


def ld_words(h: str) -> int:
    best = 0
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
                if (t == "Product" or (isinstance(t, list) and "Product" in t)) and isinstance(x.get("description"), str):
                    s = BeautifulSoup(html.unescape(x["description"]), "html.parser").get_text(" ")
                    best = max(best, nwords(s))
                st += [v for v in x.values() if isinstance(v, (dict, list))]
    return best


def page_words(h: str) -> int:
    best = ld_words(h)
    s = BeautifulSoup(h, "html.parser")
    for t in s(["script", "style", "noscript"]):
        t.decompose()
    for el in s.find_all(attrs={"class": re.compile("descr", re.I)}) + s.find_all(id=re.compile("descr", re.I)):
        tag = " ".join(el.get("class") or []) + " " + (el.get("id") or "")
        if SKIP.search(tag):
            continue
        txt = re.sub(r"^\s*(Product\s+)?Description\b", "", el.get_text(" ", strip=True), flags=re.I)
        w = nwords(txt)
        if w <= 1500:
            best = max(best, w)
    return best


def one(u: str):
    try:
        r = requests.get(u, headers=UA, timeout=25)
        if r.status_code >= 400:
            return None
        return page_words(r.text)
    except Exception:
        return None


def main():
    d = load_json("descaudit.json")
    latest = load_json("latest.json") or {}
    if not d or not latest.get("products"):
        print("descaudit.json or latest.json missing; nothing to do")
        return
    thin = {(i.get("sku") or "").upper() for i in d.get("items", [])}
    jobs = []
    for p in latest["products"]:
        sku = (p.get("sku") or "").upper()
        if sku in thin:
            for c in p.get("competitors") or []:
                if c.get("url"):
                    jobs.append((sku, c["competitor"], c["url"]))
    old = {(sku, r["u"]): r["w"] for sku, rs in (d.get("rival_copy") or {}).items() for r in rs}
    print(f"Reading {len(jobs)} rival pages for {len({j[0] for j in jobs})} thin products")
    out, bad = {}, 0
    with cf.ThreadPoolExecutor(6) as ex:
        for (sku, c, u), w in zip(jobs, ex.map(lambda j: one(j[2]), jobs)):
            if w is None:
                bad += 1
                w = old.get((sku, u))
            if w is None or w < 5:   # under 5 words = we couldn't find the description on that page
                continue
            out.setdefault(sku, []).append({"c": c, "u": u, "w": w})
    for rs in out.values():
        rs.sort(key=lambda r: -r["w"])
    d["rival_copy"] = out
    d["rival_copy_utc"] = dt.datetime.now(dt.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    (DATA / "descaudit.json").write_text(json.dumps(d, ensure_ascii=False, separators=(",", ":")))
    print(f"Done: {sum(map(len, out.values()))} counts for {len(out)} products, {bad} pages unread")


if __name__ == "__main__":
    main()

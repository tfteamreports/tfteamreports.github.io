"""
Range gaps: products in Toolforce's brands that Irish rivals sell but
toolforce.ie does not list at all.

1. Reads the whole toolforce.ie catalogue for the tracked brands from its
   brand category pages (/brands/<slug>/?limit=100&page=N; BigCommerce embeds
   every product's SKU and title in the page as BODL.categoryProducts).
2. Reads each rival's listings for those brands, from catalogue/listing pages
   (not one search per product): Shopify /products.json, WooCommerce Store API,
   BigCommerce brand pages, Powertool-platform brand categories, MDS brand search.
3. A rival listing is a gap when none of its model codes (normalised the way
   run.py matches: case, spaces, -XJ/-GB/-QW/-XE suffixes, DRA/SIP prefixes,
   config aliases) is a Toolforce SKU or appears in a Toolforce title.
   110V listings are keyed apart from 230/240V ones.
   Same tool in another pack (body-only vs kit: M18FFN-0 / -502C, DHR242Z / DHR242RTJ,
   DCD996N / DCD996P2) is not a gap: such rows are counted apart (pack_total) and listed
   last with tf_pack = the Toolforce SKUs. Every row that would be listed is also looked
   up in toolforce.ie's own search (the brand pages miss a few products) and dropped if found.
4. Writes docs/data/gaps.json (encrypt with scraper/crypt.py before committing).

  python scraper/gaps.py                    all rivals
  python scraper/gaps.py --only "THMP,MDS Tools" --max-pages 3   quick test

Polite: run.py's get() (per-site delays, config request_delay, backs off and
skips a site that keeps refusing), capped pages per rival, rivals read in
parallel (one thread per site, so each site still sees one request at a time).
"""
from __future__ import annotations

import argparse
import html
import datetime as dt
import json
import re
import sys
import time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from urllib.parse import quote, urljoin

from bs4 import BeautifulSoup

sys.path.insert(0, str(Path(__file__).resolve().parent))
import run  # noqa: E402  (reuses get, inc_vat, norm, name_codes, code_variants, tokens, _mz_price)
from run import CFG, DATA, get, inc_vat, money, name_codes, norm, tokens, _mz_price  # noqa: E402

GCFG = CFG.get("gaps") or {}
KEEP = int(GCFG.get("keep", 300))
RIVAL_BUDGET = float(GCFG.get("rival_minutes", 75)) * 60   # stop reading a rival after this long (partial)

# canonical brand -> pattern for a brand name / vendor / start of a title
BRANDS = {
    "Milwaukee": r"milwaukee",
    "DeWalt": r"de\s?walt",
    "Makita": r"makita",
    "Sealey": r"sealey",
    "Draper": r"draper",
    "SIP": r"sip(?:\s+industrial)?",
    "Autel": r"autel",
    "Ring": r"ring(?:\s+automotive)?",
}
# toolforce.ie brand category pages (the /brands/<slug>/ category holds the whole range)
TF_BRAND_PAGES = GCFG.get("toolforce_brand_pages") or [
    "milwaukee", "DeWalt", "makita-power-tools", "sealey", "draper", "sip-industrial", "ring", "autel"]
SLUGS = {  # how shops name brand pages / categories
    "Milwaukee": ["milwaukee", "milwaukee-tools", "milwaukee-power-tools"],
    "DeWalt": ["dewalt", "dewalt-tools", "dewalt-power-tools"],
    "Makita": ["makita", "makita-tools", "makita-power-tools"],
    "Sealey": ["sealey", "sealey-tools", "sealey-tools-1"],
    "Draper": ["draper", "draper-tools"],
    "SIP": ["sip", "sip-industrial"],
    "Autel": ["autel"],
    "Ring": ["ring", "ring-automotive"],
}
JUNK = re.compile(r"gift\s*(card|voucher)|e-?voucher", re.I)
FOR_SPLIT = re.compile(r"\b(?:for|fits?|suits?|to suit|use with|replaces?|compatible)\b", re.I)
THIRD_PARTY = re.compile(r"\b(to fit|suitable for|compatible with|for use with)\b", re.I)


def brand_of(*names: str, title: str = "") -> str | None:
    """Brand from a vendor/brand field (whole field starts with the brand), else
    the start of the title (first word or two), so 'Sealey ... for Milwaukee' is Sealey
    and 'Friction Ring Set' is not Ring."""
    for n in names:
        n = (n or "").strip()
        for b, pat in BRANDS.items():
            if n and re.match(rf"{pat}\b", n, re.I):
                return b
    t = re.sub(r"^[^A-Za-z0-9]+", "", title or "")
    for b, pat in BRANDS.items():
        if re.match(rf"{pat}\b", t, re.I):
            return b
    return None


# ------------------------------------------------------------ code handling
EAN = re.compile(r"^\d{12,14}$")
SPEC = re.compile(r"^(\d+X)?\d+(\.\d+)?(V|AH|MM|CM|M|W|NM|KG|L|ML|PC|PCS|PK|PIECE|IN|BAR|PSI|RPM|LTR|MTR)$")


def ok_code(c: str) -> bool:
    n = norm(c)
    if len(n) < 5 or not re.search(r"\d", n) or EAN.match(n) or SPEC.match(n):
        return False
    if re.fullmatch(r"\d{1,2}W\d{2}", n) or re.search(r"\dX\d+(\.\d+)?AH", c.upper()):
        return False
    if re.fullmatch(r"(SET|KIT|PACK|PK|PCS|NO|SIZE|TYPE|GEN|MK)-?\d{1,3}(PC|PCS|PCE|PIECE)?", n):
        return False  # "Set-13", "Set-40pc"
    if re.fullmatch(r"T\d{3}[A-Z]{1,3}|S\d{3,4}(AF|BF|DF|EF|HF|PF|VF|BEF|CHF|EHM|HM|VFR)", n):
        return False  # jigsaw / sabre blade shank types (T118A, S922EF): every brand uses them
    if re.fullmatch(r"\d+\.\d+", c) or re.fullmatch(r"(P-)?[A-Z]\d{4,6}", c.upper()):
        return False  # "1139.83" (a size); Caulfield's own page ids "g14938"
    if re.match(r"(DIN|ISO|EN|BS|IP|DN|PN)\d+$", n) or re.fullmatch(r"(\d+(\.\d+)?(V|W|AH|MM|KG|NM|BAR|L|A)){2,}", n):
        return False  # standards (DIN338) and ratings (750W/230V)
    if n.isdigit() and len(n) < 5:
        return False
    if re.match(r"^\d+(PCE|PCS?|PIECE|MMX?|CM|FT|LB|NM|IN|TPI|G|MTR?)\b", c.upper()) or "FT/LB" in c.upper():
        return False  # sizes and counts: "11pce", "184mmx", "50-300ft/lb"
    if n[0].isdigit() and re.search(r"VOLT|INCH|TEETH|TRADE|ATB|TPI|PIECE|PACK|METRIC|LITRE|WATT|CORDLESS|BRUSHLESS", n):
        return False  # spec words glued to numbers: "18volt", "24ATB", "1/4inch"
    if re.match(r"^\d+V?X\d", n) or re.fullmatch(r"\d{1,3}[A-Z]+", n):
        return False  # dimensions "210x30x24T", "5pc"-like counts
    if "/" in c and not re.search(r"\d", c.split("/")[0]):
        return False  # words glued by a slash: "Sawc/w2"
    return True


def key(c: str) -> str:
    """Normalised model code: no -XJ/-GB/-QW/-GB1/-XE region suffix, no DRA/SIP shop prefix."""
    # -0 / -0X: Milwaukee body only, without / with a case (M18VC2-0 = M18VC-2; M18FID3-0X ~ M18FID3-0)
    c = re.sub(r"\+0(X?)$", r"+-0\1", (c or "").strip())  # M18PRCDAB+0 = M18PRCDAB+-0
    c = re.sub(r"-(XJ|GB|QW|QZ|GB1|XE|0X?)$", "", c, flags=re.I)
    c = re.sub(r"(?<=\d)(XJ|XE|QW|QZ)$", "", c, flags=re.I) if re.match(r"D[A-Z]{1,3}\d", c, re.I) else c  # DeWalt DCB183XJ
    n = norm(c)
    n = re.sub(r"^MIL(?=M1[28]|\d{7,})", "", n)  # Munster/Mallow put MIL before Milwaukee codes
    n = re.sub(r"^SEA(?=[A-Z]{1,4}\d)", "", n)  # and SEA before Sealey ones (SEABS101)
    return re.sub(r"^(DRA|SIP)(?=\d{4,}$)", "", n)  # MIL: Munster's prefix on Milwaukee article nos


def keys_of(c: str, title: str) -> set[str]:
    """Keys for one code. Some shops glue the voltage onto the code (Joe McKenna
    9557NBR220, DWS727110): also try it without, keyed by the title's voltage."""
    k = key(c)
    out = vkeys(k, title)
    m = re.fullmatch(r"(.*[A-Z].*?)(110|220|230|240)", k)
    if m and len(m.group(1)) >= 5:
        out |= vkeys(m.group(1), title)
    return out


def v110(t: str) -> bool:
    return re.search(r"\b110\s?v", (t or "").lower()) is not None


def v240(t: str) -> bool:
    return re.search(r"\b2[34]0\s?v", (t or "").lower()) is not None


def vkeys(k: str, title: str) -> set[str]:
    """Keys for a code under a title: 110V listings are a different product."""
    if v110(title) and v240(title):
        return {k, k + "@110"}
    return {k + "@110"} if v110(title) else {k}


# ---------------------------------------------------------- toolforce side
def toolforce_catalogue(max_pages: int = 120) -> list[dict]:
    """Every product (sku, name) toolforce.ie lists in the tracked brands' pages."""
    base = CFG["toolforce"]["base_url"].rstrip("/")
    seen, notes = {}, []
    for slug in TF_BRAND_PAGES:
        got = 0
        for page in range(1, max_pages + 1):
            html = get(f"{base}/brands/{slug}/?limit=100&page={page}").text
            m = re.search(r'var BODL = JSON\.parse\("((?:[^"\\]|\\.)*)"\)', html)
            if not m:
                raise RuntimeError(f"toolforce.ie /brands/{slug}/ page {page}: product list not found")
            d = json.loads(json.loads('"' + m.group(1) + '"'))
            items = d.get("categoryProducts") or []
            new = [i for i in items if i.get("id") not in seen]
            for i in new:
                seen[i.get("id")] = i
            got += len(new)
            if not new:
                break
        notes.append(f"{slug} {got}")
        if got == 0:
            raise RuntimeError(f"toolforce.ie /brands/{slug}/ listed nothing: refusing to call everything a gap")
    print(f"toolforce.ie: {len(seen)} products in {len(TF_BRAND_PAGES)} brand pages ({', '.join(notes)})")
    return [{"sku": i.get("sku") or "", "name": i.get("name") or ""} for i in seen.values()]


def toolforce_keys(products: list[dict]) -> set[str]:
    """Every code Toolforce lists, as keys (with @110 for 110V items), plus every
    code-like word in its titles."""
    aliases = {norm(k): [str(x) for x in v] for k, v in (CFG.get("aliases") or {}).items()}
    keys: set[str] = set()
    for i in products:
        name, sku = i.get("name") or "", (i.get("sku") or "").strip()
        codes = run.code_variants([sku, *name_codes(name), *aliases.get(norm(sku), [])])
        ks = {key(c) for c in codes if c}
        # every code-like word in the title too ("exclude if Toolforce title contains the code")
        words = [norm(w) for w in re.split(r"[\s,/()|]+", name.replace("-", " ")) if norm(w)]
        ks |= {key(t) for t in tokens(name)} | {a + b for a, b in zip(words, words[1:])}
        mine: set[str] = set()
        for k in ks:
            if len(k) >= 4:
                mine |= vkeys(k, name)
                if not v110(name):
                    mine.add(k)
                if re.search(r"110V?$", k):  # the code itself says 110V (PC200SD110V) even if the title doesn't
                    mine |= {k, k + "@110"}
        b = brand_of(title=name) or next((b for b, pat in BRANDS.items() if re.search(rf"\b{pat}\b", name, re.I)), None)
        keys |= {bk for k in mine for bk in ([bkey(k, b)] if b else [bkey(k, x) for x in BRANDS])}
    return keys


def bkey(k: str, brand: str) -> str:
    """Short all-digit codes (Draper 05781, SIP 05781) belong to one brand: key them with it."""
    return f"{brand}#{k}" if re.fullmatch(r"\d{4,6}(@110)?", k) else k


# ------------------------------------------------------------- rival readers
# each reader yields dicts: brand, title, codes (list, most specific first), price (inc VAT),
# url, in_stock (True/False/None), image

def _listing(brand, title, codes, price, url, stock, image):
    return {"brand": brand, "title": re.sub(r"\s+", " ", html.unescape(title or "")).strip(), "codes": codes,
            "price": price, "url": url, "in_stock": stock, "image": image or None}


def read_shopify(comp, max_pages, deadline):
    base = comp["base_url"].rstrip("/")
    inc = comp.get("prices_include_vat", True)
    for page in range(1, max_pages + 1):
        if time.time() > deadline:
            raise TimeoutError("time budget used")
        ps = get(f"{base}/products.json?limit=250&page={page}").json().get("products") or []
        if not ps:
            return
        for p in ps:
            title = p.get("title") or ""
            b = brand_of(p.get("vendor"), title=title)
            if not b:
                continue
            img = ((p.get("images") or [{}])[0] or {}).get("src")
            for v in p.get("variants") or []:
                vt = v.get("title") or ""
                t = title if vt in ("", "Default Title") else f"{title} {vt}"
                price = inc_vat(money(v.get("price")), inc)
                url = f"{base}/products/{p.get('handle')}" + (f"?variant={v['id']}" if len(p["variants"]) > 1 else "")
                yield _listing(b, t, [*name_codes(t), v.get("sku") or ""], price, url, bool(v.get("available")), img)


def read_woo(comp, max_pages, deadline):
    base = comp["base_url"].rstrip("/")
    inc = comp.get("prices_include_vat", True)
    for page in range(1, max_pages + 1):
        if time.time() > deadline:
            raise TimeoutError("time budget used")
        r = get(f"{base}/wp-json/wc/store/v1/products?per_page=100&page={page}")
        items = r.json() if r.text.strip().startswith("[") else []
        if not items:
            return
        for it in items:
            title = re.sub(r"<[^>]+>", " ", it.get("name") or "")
            title = re.sub(r"&#0?38;|&amp;", "&", title)
            slug = (it.get("permalink") or "").rstrip("/").rsplit("/", 1)[-1].replace("-", " ")
            bnames = [x.get("name") for x in (it.get("brands") or []) if isinstance(x, dict)]
            bnames += [t.get("name") for at in (it.get("attributes") or []) if (at.get("name") or "").lower() == "brand"
                       for t in (at.get("terms") or [])]  # Triace: brand is a product attribute, titles omit it
            b = brand_of(*bnames, title=title) or brand_of(title=slug)
            if not b:
                continue
            pr = it.get("prices") or {}
            try:
                val = int(pr.get("price")) / 10 ** int(pr.get("currency_minor_unit", 2))
            except (TypeError, ValueError):
                continue
            img = ((it.get("images") or [{}])[0] or {})
            yield _listing(b, title, [*name_codes(title), it.get("sku") or ""], inc_vat(val, inc),
                           it.get("permalink"), it.get("is_in_stock"), img.get("thumbnail") or img.get("src"))
        tp = r.headers.get("X-WP-TotalPages")
        if tp and page >= int(tp):
            return


def read_bigcommerce(comp, max_pages, deadline):
    base = comp["base_url"].rstrip("/")
    sm = get(f"{base}/xmlsitemap.php?type=brands&page=1").text
    pages = []
    for loc in re.findall(r"<loc>([^<]+)</loc>", sm):
        seg = loc.rstrip("/").rsplit("/", 1)[-1].replace(".html", "").lower()
        b = next((b for b, ss in SLUGS.items() if seg in [s.lower() for s in ss]), None)
        if b:
            pages.append((b, loc.replace("&amp;", "&")))
    if not pages:
        raise RuntimeError("no brand pages for our brands in its sitemap")
    for b, url in pages:
        seen = set()
        for page in range(1, max_pages + 1):
            if time.time() > deadline:
                raise TimeoutError("time budget used")
            try:
                r = get(f"{url}{'&' if '?' in url else '?'}limit=100&page={page}")
            except Exception as e:  # noqa: BLE001
                print(f"  {comp['name']}: {b} page {page}: {e}")
                break
            if r.url.split("?")[0].rstrip("/") != url.split("?")[0].rstrip("/"):
                print(f"  {comp['name']}: {b} brand page redirects to {r.url}, skipped")
                break  # Munster's /ring/ redirects to a product page
            soup = BeautifulSoup(r.text, "html.parser")
            cards = soup.select("li.product") or soup.select("article.card")
            new = 0
            for card in cards:
                a = card.select_one(".card-title a, h4 a, h3 a")
                if not a or a.get("href") in seen:
                    continue
                seen.add(a.get("href"))
                new += 1
                title = a.get_text(" ", strip=True)
                text = card.get_text(" ", strip=True)
                m = re.search(r"€\s*([\d,]+\.\d{2})\s*\(Inc\.?\s*VAT\)", text, re.I)
                if m:
                    price = float(m.group(1).replace(",", ""))
                else:
                    el = card.select_one(".price--withTax, .price")
                    price = inc_vat(money(el.get_text() if el else None), comp.get("prices_include_vat", True))
                img = card.select_one("img")
                src = img and (img.get("data-src") or img.get("src"))
                if src and ("ProductDefault" in src or "loading.svg" in src):
                    src = None
                # card text often carries the shop's SKU after the title (Munster: MIL4931416493-...)
                after = text.split(title, 1)[-1][:80] if title in text else ""
                codes = [*name_codes(title), *[c for c in name_codes(after) if not c.startswith("€")]]
                yield _listing(brand_of(title=title) or b, title, codes, price, a["href"].split("?")[0],
                               "out of stock" not in text.lower(), src)
            if not new:
                break


def read_powertool(comp, max_pages, deadline):
    """Powertool / Toolfix / ToolGuy / Joe McKenna / Caulfield: brand categories
    /c/<brand>/<id> (found in the home page menu), 240 per page."""
    base = comp["base_url"].rstrip("/")
    home = get(base + "/").text
    cats = {}
    for slug, cid in re.findall(r'href="\s*(?:https?://[^/"]+)?/c/([a-z0-9-]+)/(\d+)"', home, re.I):
        b = next((b for b, ss in SLUGS.items() if slug.lower() in ss), None)
        if b and b not in cats:
            cats[b] = f"/c/{slug}/{cid}"
    if not cats:
        raise RuntimeError("no brand categories for our brands in its menu")
    for b, path in cats.items():
        seen = set()
        for page in range(1, max_pages + 1):
            if time.time() > deadline:
                raise TimeoutError("time budget used")
            soup = BeautifulSoup(get(f"{base}{path}/perpage_240/page_{page}").text, "html.parser")
            new = 0
            for info in soup.select(".mz_list_priInfo"):
                a = info.select_one("h3 a")
                if not a or a.get("href") in seen:
                    continue
                seen.add(a["href"])
                new += 1
                title = a.get_text(" ", strip=True)
                bn = info.select_one(".mz_brandName")
                h4 = info.find("h4")
                price = _mz_price(h4, comp.get("prices_include_vat", True)) if h4 else None
                card = info.find_parent(class_="mz_product_info")
                card = card.parent if card is not None else None
                img = card.select_one("img") if card is not None else None
                src = img and (img.get("data-src") or img.get("src"))
                code = a["href"].rstrip("/").rsplit("/", 1)[-1]  # shop's own code, usually the maker's
                yield _listing(brand_of(bn.get_text() if bn else "", title=title) or b, title,
                               [code, *name_codes(title)], price, urljoin(base, a["href"]),
                               None, urljoin(base, src) if src else None)
            if not new:
                break


def read_mds(comp, max_pages, deadline):
    base = comp["base_url"].rstrip("/")
    names = {"Milwaukee": "milwaukee", "DeWalt": "dewalt", "Makita": "makita", "Sealey": "sealey",
             "Draper": "draper", "SIP": "sip", "Autel": "autel", "Ring": "ring"}
    def total(h):  # "1,425 products" on the results page
        m = re.search(r"([\d,]+)\s*(?:products|results|items)", h, re.I)
        return int(m.group(1).replace(",", "")) if m else None
    everything = total(get(f"{base}/search//1").text)
    for b, q in names.items():
        n = total(get(f"{base}/search//1?By%20Brand={quote(q)}").text)
        if n is None or n == everything:
            continue  # brand not stocked: the site ignores the filter and lists everything
        seen = set()
        for page in range(1, max_pages + 1):
            if time.time() > deadline:
                raise TimeoutError("time budget used")
            soup = BeautifulSoup(get(f"{base}/search//{page}?By%20Brand={quote(q)}").text, "html.parser")
            new = 0
            for box in soup.select(".pb_box"):
                a = box.select_one(".pb_title a")
                if not a or a.get("href") in seen:
                    continue
                seen.add(a["href"])
                new += 1
                title = a.get_text(" ", strip=True)
                el = None
                for sel in (".nowprice", ".mainprice"):
                    blk = box.select_one(sel)
                    if blk is not None and "hidden" not in (blk.get("class") or []):
                        el = blk.select_one(".pb_inc_vat")
                        break
                price = money(el.get_text(" ", strip=True)) if el else None
                img = box.select_one(".pb_image img")
                slug = a["href"].rstrip("/").rsplit("/", 1)[-1]
                yield _listing(b, title, [*name_codes(title), *name_codes(slug.split("---")[0].replace("-", " "))],
                               price, urljoin(base, a["href"]),
                               "OUT OF STOCK" not in box.get_text(" ", strip=True).upper(),
                               urljoin(base, img["src"]) if img and img.get("src") else None)
            if not new:
                break


READERS = {  # rival type in config.yaml -> (reader, default page cap)
    "shopify_suggest": (read_shopify, 80),
    "woo_store": (read_woo, 130),
    "bigcommerce_search": (read_bigcommerce, 40),
    "powertool_search": (read_powertool, 25),
    "mds_search": (read_mds, 150),
}


def scan_rival(comp, max_pages=None):
    name = comp["name"]
    reader, cap = READERS[comp["type"]]
    t0 = time.time()
    out, status = [], "ok"
    try:
        for it in reader(comp, max_pages or cap, t0 + RIVAL_BUDGET):
            if it["price"] and it["title"]:
                out.append(it)
    except TimeoutError:
        status = "partial: time budget used"
    except Exception as e:  # noqa: BLE001
        status = ("partial: " if out else "skipped: ") + str(e)[:120]
    print(f"  {name}: {len(out)} listings in our brands, {status} ({(time.time() - t0) / 60:.1f} min)", flush=True)
    return name, out, status


# ----------------------------------------------------------------- gaps
def find_gaps(tf_keys: set[str], scans: list[tuple[str, list[dict], str]]) -> list[dict]:
    parent: dict[str, str] = {}

    def find(x):
        while parent.setdefault(x, x) != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    # a "code" one shop uses on several different products is a spec, not a model code
    per: dict[tuple[str, str], set[str]] = {}
    for rival, items, _ in scans:
        for it in items:
            for c in it["codes"]:
                if c and ok_code(c):
                    per.setdefault((rival, norm(c)), set()).add(re.sub(r"\W", "", it["title"].lower())[:60])
    # (but a code Toolforce lists is kept: Toolfix puts M18FPS55-0P on the saw and two rail bundles)
    common = {k for (r, k), ts in per.items() if len(ts) >= 3
              and not (re.fullmatch(r"[A-Z]+\d[A-Z0-9]{3,}", k) and key(k) in tf_keys)}

    listings, linked = [], {}
    for rival, items, _ in scans:
        for it in items:
            t = it["title"]
            if JUNK.search(t) or THIRD_PARTY.search(t):
                continue
            # codes after "for"/"fits" name the tool an accessory goes with ("Filter for M18VC2")
            parts = FOR_SPLIT.split(t, maxsplit=1)
            after = {norm(c) for c in name_codes(parts[-1])} - {norm(c) for c in name_codes(parts[0])} if len(parts) > 1 else set()
            plus = re.findall(r"\b[A-Z][A-Z0-9]*\d[A-Z0-9]*\+-?0X?\b", t, re.I)  # M18PRCDAB+0 (name_codes skips the +)
            codes = [c for c in [*it["codes"], *plus] if c and ok_code(c) and norm(c) not in common and norm(c) not in after]
            if not codes:
                continue
            # main codes: the first two distinct ones (title codes later in a kit title are
            # often its battery/charger, so they don't count)
            byk = {}
            for c in codes:
                byk.setdefault(key(c), c)
            main = list(byk.values())[:2]
            ks = set().union(*(keys_of(c, t) for c in main))
            # a short prefix word written apart ("IR FL500", "L4 CLLP-301C") is part of the code
            words = re.split(r"[\s,()|]+", t)
            glued = {key(w + c) for i, w in enumerate(words[:-1]) for c in main
                     if re.fullmatch(r"[A-Za-z0-9]{1,3}", w) and words[i + 1].strip(".-").upper() == c.upper()}
            ks = {bkey(k, it["brand"]) for k in ks}
            hit = (ks | {bkey(k, it["brand"]) for k in glued}) & tf_keys
            if hit:  # Toolforce lists it; its other codes here (article no.) are Toolforce's too
                for k in ks - hit:
                    linked.setdefault(k, set()).add(rival)
                continue
            listings.append((rival, it, sorted(ks), main))
    # an article no. that rivals print beside a code Toolforce lists (ToolGuy "4933478777 M18FPS55-0P")
    # names the same product when at least two rivals pair them
    tf_linked = {k for k, rs in linked.items() if len(rs) >= 2}
    listings = [x for x in listings if not set(x[2]) & tf_linked]
    # group listings of the same product across rivals. Two codes are the same product
    # (model code + article no.) only when at least two rivals list them together, so a
    # one-off "M18CBS125 Bandsaw Blades 48390521" title doesn't merge blade and saw.
    support: dict[str, set[str]] = {}
    pairs: dict[tuple[str, str], set[str]] = {}
    for rival, it, ks, _ in listings:
        for k in ks:
            support.setdefault(k, set()).add(rival)
        for i, a in enumerate(ks):
            for b in ks[i + 1:]:
                pairs.setdefault((a, b), set()).add(rival)
    for (a, b), rs in pairs.items():
        if len(rs) >= 2:
            parent[find(b)] = find(a)
    groups: dict[str, dict] = {}
    for rival, it, ks, main in listings:
        k = max(ks, key=lambda k: (len(support[k]), -ks.index(k)))  # the code most rivals use
        g = groups.setdefault(find(k), {"listings": [], "codes": [], "first": []})
        g["listings"].append((rival, it))
        g["codes"] += main
        g["first"].append(main[0])
    items = []
    for g in groups.values():
        best = {}  # one row per rival: in stock first, then cheapest
        for rival, it in g["listings"]:
            cur = best.get(rival)
            rank = (it["in_stock"] is False, it["price"])
            if cur is None or rank < (cur["in_stock"] is False, cur["price"]):
                best[rival] = it
        rivals = sorted(({"name": r, "price": round(i["price"], 2), "url": i["url"], "in_stock": i["in_stock"]}
                         for r, i in best.items()), key=lambda x: (x["in_stock"] is False, x["price"]))
        if len(rivals) >= 3:  # a listing far below the others is a part/accessory caught by the code
            ps = sorted(r["price"] for r in rivals)
            med = ps[len(ps) // 2]
            rivals = [r for r in rivals if r["price"] >= 0.4 * med]
        live = [r for r in rivals if r["in_stock"] is not False]
        prices = [r["price"] for r in (live or rivals)]
        min_price = min(prices)
        if min_price < 5 and len(rivals) < 3:
            continue  # spare parts / small bits
        # display code: the most used code with letters (a model code), else the most used
        cnt: dict[str, int] = {}
        for c in g["codes"]:
            c = re.sub(r"-(XJ|GB|QW|GB1|XE)$", "", c.strip(), flags=re.I).upper()
            c = re.sub(r"^MIL(?=M1[28]|\d{7,})", "", c)
            cnt[c] = cnt.get(c, 0) + 1
        code = max(cnt, key=lambda c: (cnt[c], bool(re.search(r"[A-Z]", c)), -len(c)))
        brands = [i["brand"] for _, i in g["listings"]]
        brand = max(set(brands), key=brands.count)
        # display title: one that names the brand and isn't all capitals, in stock first
        first = max((i for _, i in g["listings"]),
                    key=lambda i: (bool(re.search(BRANDS[brand], i["title"], re.I)), not i["title"].isupper(),
                                   i["in_stock"] is not False, -abs(len(i["title"]) - 70)))
        title = first["title"]
        if not re.search(BRANDS[brand], title, re.I):
            title = f"{brand} {title}"
        items.append({
            "code": code,
            "brand": brand,
            "title": title,
            "volt110": v110(first["title"]),
            "rivals": rivals,
            "rival_count": len(rivals),
            "in_stock_count": len(live),
            "min_price": round(min_price, 2),
            "avg_price": round(sum(r["price"] for r in rivals) / len(rivals), 2),
            "image": next((i["image"] for _, i in g["listings"] if i.get("image")), None),
            "_codes": list(dict.fromkeys([code, *g["first"], *g["codes"]])),  # for the pack / site checks, not written out
            "_first": list(dict.fromkeys(g["first"])),
        })
    items.sort(key=lambda x: (-x["rival_count"], x["min_price"]))  # most rivals, then cheapest rival price (user 3 Dec)
    return items


def keep_items(items: list[dict]) -> list[dict]:
    """Top KEEP overall, plus each brand's top PER_BRAND so the brand filter has
    Sealey/Draper/SIP rows too (those gaps rarely reach the most rivals). Order kept."""
    per = int(GCFG.get("per_brand", 25))
    top = set(range(min(KEEP, len(items))))
    seen: dict[str, int] = {}
    for n, it in enumerate(items):
        seen[it["brand"]] = seen.get(it["brand"], 0) + 1
        if seen[it["brand"]] <= per:
            top.add(n)
    return [items[n] for n in sorted(top)]


# ------------------------------------------------ same tool, different pack
# Body-only vs kit (Milwaukee M18FFN-0 / -502C, Makita DHR242Z / DHR242RTJ, DeWalt
# DCD996N / DCD996P2) is the same tool in another pack: not a range gap. Those rows
# are kept apart and flagged "Toolforce sells a different pack".
MIL_PACK = re.compile(r"^((?:M12|M18|M28|M4|MX|L4|C12|C18|HD18|HD28)[A-Z0-9/]*?[A-Z0-9])-(\d{1,3}[A-Z]{0,3})$")
DW_PACK = re.compile(r"^(DC[A-Z]{1,3}\d{3,4}[A-Z]?)(N|NT|NX|NJ|[PDMEHLTXY]\d|[PDMEHLTXY]\dT)$")
MK_PACK = re.compile(r"^([DGB][A-Z]{1,4}\d{3,4}[A-Z]?)(Z|ZJ|ZK|ZX|ZU|[RS][A-Z]{1,2}[JEKX]?|PT2|PG2|RT2|J)$")


def pack_base(c: str) -> str | None:
    """The tool's model without its pack suffix, or None if the code has no pack part."""
    c = re.sub(r"-(XJ|GB|QW|QZ|GB1|XE)$", "", (c or "").strip().upper())
    c = re.sub(r"^MIL(?=M1[28])", "", re.sub(r"\s+", "", c))
    for pat, tag in ((MIL_PACK, "MIL"), (DW_PACK, "DW"), (MK_PACK, "MK")):
        m = pat.match(c)
        if m:
            return f"{tag}:{norm(m.group(1))}"
    m = re.fullmatch(r"([A-Z]{2,5}\d{2,5}[A-Z]?)BP", c)  # Sealey ...BP: blister / multi pack of the same part
    if m:
        return f"RAW:{m.group(1)}"
    return None


def bare_bases(c: str) -> set[str]:
    """Bases a Toolforce code with no pack part stands for (C18PCG/310C, ACX01)."""
    c = re.sub(r"-(XJ|GB|QW|QZ|GB1|XE)$", "", (c or "").strip().upper())
    out = {f"RAW:{norm(c)}"} if re.fullmatch(r"[A-Z]{2,5}\d{2,5}[A-Z]?", c) else set()
    if re.match(r"(M12|M18|M28|M4|MX|L4|C12|C18|HD18|HD28)[A-Z]", c) and "-" not in c:
        out.add(f"MIL:{norm(c)}")
    return out


def tf_families(products: list[dict]) -> dict[str, list[str]]:
    """pack_base -> Toolforce SKUs of that tool (any pack)."""
    fam: dict[str, list[str]] = {}
    for p in products:
        sku = (p.get("sku") or "").strip()
        head = FOR_SPLIT.split(p.get("name") or "", maxsplit=1)[0]  # not "Sleeve for M12FCIWG3"
        bases = {pack_base(c) for c in {sku, *name_codes(head)}} - {None}
        bases |= bare_bases(sku) if re.search(r"[A-Za-z]", sku) else {b for c in name_codes(head) for b in bare_bases(c)}
        for b in bases:
            if sku not in fam.setdefault(b, []):
                fam[b].append(sku)
    return fam


def mark_pack(it: dict, fam: dict[str, list[str]]) -> None:
    if v110(it["title"]):
        return  # 110V is its own product
    for c in [it["code"], *it["_first"]]:
        b = pack_base(c)
        if b and b in fam:
            it["tf_pack"] = fam[b][:3]
            return


# ------------------------------------------------ toolforce.ie search check
# The brand pages miss a few products (e.g. SIP09593 Fireball XD100 is on the site but not
# on /brands/sip-industrial/), so every row that would be listed is also looked up in
# toolforce.ie's own search before it is called a gap.
def _same(code: str, brand: str, volt110: bool, sku: str, name: str) -> bool:
    if v110(name) != volt110 and not (v110(name) and v240(name)):
        return False
    if key(sku) == key(code):
        return True
    head = FOR_SPLIT.split(name, maxsplit=1)[0]  # "Sleeve for M12FCIWG3" is not the M12FCIWG3
    if not re.search(BRANDS[brand], name, re.I) and brand_of(title=name) not in (None, brand):
        return False
    nc = key(code)
    return len(nc) >= 5 and nc in {key(t) for t in tokens(head)} | {key(t) for t in name_codes(head)}


def site_check(it: dict) -> str:
    """'listed', 'pack' (sets tf_pack) or 'gap', from toolforce.ie search for the row's codes."""
    base = CFG["toolforce"]["base_url"].rstrip("/")
    alt = [c for c in it["_first"] if re.search(r"[A-Z]", c.upper())]
    qs = alt[:1] if it["code"].isdigit() and alt else [it["code"]]  # one search per row: the model code
    for q in qs:
        try:
            h = get(f"{base}/search.php?search_query={quote(q)}").text
        except Exception:  # noqa: BLE001
            return "gap"
        m = re.search(r'var BODL = JSON\.parse\("((?:[^"\\]|\\.)*)"\)', h)
        if not m:
            continue
        found = ((json.loads(json.loads('"' + m.group(1) + '"')).get("search") or {}).get("products") or [])[:12]
        for f in found:
            sku, name = f.get("sku") or "", f.get("name") or ""
            if any(_same(c, it["brand"], it["volt110"], sku, name) for c in {q, it["code"]}):
                it["tf_listed"] = sku
                return "listed"
        if "tf_pack" not in it:
            mark_pack(it, tf_families([{"sku": f.get("sku"), "name": f.get("name")} for f in found]))
    return "pack" if it.get("tf_pack") else "gap"


def select(items: list[dict], fam: dict[str, list[str]], check: bool = True) -> tuple[list, list, dict]:
    """Rows to list: real gaps (top KEEP + each brand's top), each confirmed missing on
    toolforce.ie search; then up to pack_keep 'different pack' rows."""
    for it in items:
        mark_pack(it, fam)
    stats = {"site_checked": 0, "site_listed": 0, "site_pack": 0}
    run.HOST_DELAY[run._host(CFG["toolforce"]["base_url"])] = 0.6  # our own site: shorter pause between searches
    done: set[int] = set()
    for _ in range(6):
        real = [i for i in items if not i.get("tf_pack") and not i.get("tf_listed")]
        kept = keep_items(real)
        todo = [i for i in kept if id(i) not in done]
        if not check or not todo:
            break
        with ThreadPoolExecutor(max_workers=5) as ex:
            res = list(ex.map(site_check, todo))
        for i, r in zip(todo, res):
            done.add(id(i))
            stats["site_checked"] += 1
            stats["site_listed"] += r == "listed"
            stats["site_pack"] += r == "pack"
        print(f"  toolforce.ie search: {len(todo)} rows checked, {res.count('listed')} listed, {res.count('pack')} other pack", flush=True)
    real = [i for i in items if not i.get("tf_pack") and not i.get("tf_listed")]
    packs = [i for i in items if i.get("tf_pack") and not i.get("tf_listed")]
    return real, packs, stats


def main():
    ap = argparse.ArgumentParser(description="Toolforce range gaps")
    ap.add_argument("--only", help="comma-separated rival names (test)")
    ap.add_argument("--max-pages", type=int, help="page cap per brand/rival (test)")
    ap.add_argument("--out", default=str(DATA / "gaps.json"))
    ap.add_argument("--scan-cache", help="(test) save/reuse the rival listings here")
    ap.add_argument("--no-site-check", action="store_true", help="(test) skip the toolforce.ie search check")
    ap.add_argument("--tf-cache", help="(test) read/write the toolforce.ie code keys here instead of re-reading the site")
    a = ap.parse_args()
    t0 = time.time()
    skip = {s["name"]: s.get("reason", "") for s in (GCFG.get("skip") or [])}
    comps = [c for c in CFG["competitors"] if c["name"] not in skip and c["type"] in READERS]
    if a.only:
        want = {s.strip() for s in a.only.split(",")}
        comps = [c for c in comps if c["name"] in want]
    unsupported = [c["name"] for c in CFG["competitors"] if c["type"] not in READERS and c["name"] not in skip]
    print(f"Range gaps: {len(comps)} rivals to read", flush=True)
    with ThreadPoolExecutor(max_workers=len(comps) + 1) as ex:
        cache = Path(a.tf_cache) if a.tf_cache else None
        if cache and cache.exists():
            c = json.loads(cache.read_text())
            tf = ex.submit(lambda: c)
        else:
            tf = ex.submit(toolforce_catalogue)
        sc = Path(a.scan_cache) if a.scan_cache else None
        if sc and sc.exists():
            scans = [tuple(x) for x in json.loads(sc.read_text())]
        else:
            scans = list(ex.map(lambda c: scan_rival(c, a.max_pages), comps))
            if sc:
                sc.write_text(json.dumps(scans))
        tf_products = tf.result()
        if cache and not cache.exists():
            cache.write_text(json.dumps(tf_products))
    tf_keys, tf_count = toolforce_keys(tf_products), len(tf_products)
    items = find_gaps(tf_keys, scans)
    real, packs, stats = select(items, tf_families(tf_products), check=not a.no_site_check)
    rows = keep_items(real) + packs[:int(GCFG.get("pack_keep", 60))]
    for r in rows:
        r.pop("_codes", None), r.pop("_first", None), r.pop("tf_listed", None)
    scanned = [{"name": n, "products": len(it), "status": st} for n, it, st in scans]
    scanned += [{"name": n, "products": 0, "status": "skipped: " + (r or "no catalogue reader")} for n, r in skip.items()]
    scanned += [{"name": n, "products": 0, "status": "skipped: no catalogue reader"} for n in unsupported]
    out = {
        "updated_utc": dt.datetime.now(dt.timezone.utc).isoformat(timespec="seconds"),
        "toolforce_products": tf_count,
        "total_gaps": len(real),
        "pack_total": len(packs),       # same tool, Toolforce sells another pack (body vs kit): not counted as gaps
        "before_checks": len(items),
        **stats,
        "minutes": round((time.time() - t0) / 60, 1),
        "items": rows,
        "rivals_scanned": scanned,
    }
    Path(a.out).write_text(json.dumps(out, ensure_ascii=False, separators=(",", ":")))
    print(f"{len(real)} gaps + {len(packs)} other-pack ({len(out['items'])} rows kept, {stats}) of {len(items)} from {sum(len(i) for _, i, _ in scans)} rival listings "
          f"in {(time.time() - t0) / 60:.1f} min -> {a.out}")
    for it in real[:10]:
        print(f"  {it['rival_count']}  {it['code']:<20} €{it['min_price']:<9} {it['title'][:70]}")


if __name__ == "__main__":
    main()

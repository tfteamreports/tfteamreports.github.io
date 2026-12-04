"""Product type for every toolforce.ie product (tracked ones always included), from toolforce.ie's own categories.

Reads each category page's BODL.categoryProducts (the same data gaps.py uses),
puts every tracked SKU in the most specific category it appears in, then folds
those categories into the short list of types the dashboard's Type filter shows.

  python scraper/ptypes.py --out docs/data/types.json     (weekly, desc-audit.yml)

Needs docs/data/latest.json (decrypted) for the tracked SKUs. If toolforce.ie
blocks the run, the previous types.json is kept as it was.
"""
import argparse, json, re, sys, time
from pathlib import Path
import requests

BASE = "https://toolforce.ie"
UA = {"User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/131.0 Safari/537.36"}

# category path -> type shown on the dashboard. Order does not matter: a product
# goes to the smallest (most specific) listed category it is in; GENERIC ones are
# used only when it is in nothing more specific.
T = {
 "Drills & drivers": ["/workshop/power-tools/cordless-drills/", "/workshop/power-tools/sds-hammer-drills/", "/workshop/power-tools/impact-driver/", "/workshop/power-tools/magnetic-drills/"],
 "Impact wrenches & ratchets": ["/workshop/power-tools/cordless-impact-wrench/", "/workshop/power-tools/cordless-ratchet/", "/power-tools/cordless-digital-torque-wrenches/"],
 "Grinders & cutters": ["/workshop/power-tools/angle-grinders/", "/workshop/power-tools/die-grinder-cut-off-tool/", "/power-tools/cordless-cut-off-saws/", "/power-tools/cordless-band-files/", "/workshop/power-tools/multi-tools/", "/power-tools/cordless-pipe-cutters/", "/power-tools/cordless-rebar-tools/", "/power-tools/cordless-cable-strippers/"],
 "Saws": ["/workshop/power-tools/circular-saw/", "/workshop/power-tools/reciprocating-saw/", "/workshop/power-tools/cordless-mitre-saw/", "/power-tools/table-saws/", "/power-tools/plunge-saws/", "/workshop/power-tools/jigsaw/", "/workshop/power-tools/cordless-bandsaw/", "/workshop/power-tools/metal-cutting-saw/"],
 "Batteries & chargers": ["/workshop/power-tools/batteries-chargers/"],
 "Kits & twin packs": ["/workshop/power-tools/kits-and-twin-packs/"],
 "Blades, bits & accessories": ["/power-tools/power-tool-accessories/", "/workshop/workshop-consumables/"],
 "Hand tools": ["/workshop/hand-tools/"],
 "Air tools & compressors": ["/air-tools/", "/power-tools/cordless-air-compressors/", "/power-tools/cordless-dust-blowers/"],
 "Garden": ["/home-garden/hedge-trimmer/", "/home-garden/garden-multi-tools/", "/home-garden/leaf-blowers/", "/workshop/power-tools/cordless-blower/", "/weedkiller-sprayer/", "/home-garden/cultivator-tillers/", "/home-garden/garden-lawn-edgers/", "/home-garden/grass-trimmers-and-strimmers/", "/home-garden/chainsaw/", "/home-garden/lawnmower/", "/home-garden/power-washers/", "/home-garden/garden-hand-tools/", "/workshop/power-tools/garden-power-tools/"],
 "Lighting & radios": ["/workshop/power-tools/lighting/", "/workshop/lighting/", "/workshop/power-tools/radio/"],
 "Woodwork & fixing": ["/workshop/power-tools/nail-gun/", "/power-tools/routers/", "/workshop/power-tools/planers/", "/workshop/power-tools/sanders/", "/power-tools/polishers/", "/workshop/power-tools/laser-level/", "/workshop/power-tools/caulking-gun/", "/workshop/power-tools/rivet-tool/", "/workshop/power-tools/heat-guns/", "/workshop/power-tools/soldering-iron/", "/power-tools/paddle-mixers/", "/workshop/power-tools/vacuum-dust-extraction/"],
 "Welding": ["/welding/mig-welding/", "/welding/tig-welding/", "/welding/arc-welders/", "/welding/plasma-cutters/", "/welding/welding-accessories/", "/welding/welding-ppe/"],
 "Storage": ["/workshop/tool-storage/storage-boxes/", "/top-chest-tool-boxes/", "/workshop/tool-storage/modular-tool-storage-system/", "/workshop/tool-storage/socket-racks/", "/workshop/tool-storage/rollcab/", "/tool-storage/foam-inserts/", "/tool-storage/combo-tool-boxes/", "/workshop/tool-storage/cantilever-tool-boxes/", "/tool-storage/storage-cabinets/", "/tool-storage/van-storage/"],
 "Garage & motoring": ["/motoring/oils-fluids/", "/workshop/body-shop-equipment/", "/workshop/engineering-machinery/", "/booster-packs-jump-starters/", "/workshop/diagnostic-equipment/", "/workshop/garage-equipment/", "/workshop/fans-ventilation/", "/workshop/lifting-moving/", "/motoring/portable-tyre-inflators-and-puncture-repair/", "/workshop/fluid-handling/", "/motoring/car-key-batteries/", "/workshop/motorbike-tools/", "/workshop/power-tools/cordless-grease-gun/", "/workshop/power-tools/cordless-fluid-handling/", "/motoring/battery-chargers-maintainers/", "/workshop/heat/", "/workshop/generators/", "/workshop/pump/"],
 "Clothing & PPE": ["/clothing-and-ppe/safety-glasses/", "/clothing/gloves/", "/clothing/workwear/", "/clothing-and-ppe/ear-protection/", "/clothing-and-ppe/dust-masks-respirators/", "/clothing-and-ppe/work-boots-safety-footwear/", "/workshop/power-tools/heated-workwear/"],
}
GENERIC = {"Storage": ["/workshop/tool-storage/"], "Garden": ["/home-garden/"], "Garage & motoring": ["/motoring/", "/workshop/farm-tools/"],
           "Clothing & PPE": ["/clothing/"], "Welding": ["/welding/"], "Other": ["/workshop/power-tools/tool-only/", "/workshop/power-tools/"]}


# products in no category (Toolforce's own bundles etc.): guess from the title
NAME_RULES = [(r"\bpiece\b.*\bkit\b|power tool kit|twin pack", "Kits & twin packs"), (r"\bsaw\b", "Saws"),
              (r"\bbits?\b|\bblades?\b|\bdiscs?\b", "Blades, bits & accessories"), (r"drain pan|oil|jack|axle stand", "Garage & motoring"),
              (r"\bdrill|\bdriver\b", "Drills & drivers"), (r"impact wrench|ratchet", "Impact wrenches & ratchets")]


def category_skus(path, s):
    skus = set()
    for page in range(1, 60):
        r = s.get(f"{BASE}{path}?limit=100&page={page}", headers=UA, timeout=40)
        r.raise_for_status()
        m = re.search(r'var BODL = JSON\.parse\("((?:[^"\\]|\\.)*)"\)', r.text)
        if not m:
            raise RuntimeError(f"{path}: product list not found (blocked?)")
        items = json.loads(json.loads('"' + m.group(1) + '"')).get("categoryProducts") or []
        new = {str(i.get("sku") or "").strip() for i in items} - skus - {""}
        if not new:
            break
        skus |= new
        time.sleep(0.3)
    return skus


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--out", default="docs/data/types.json")
    ap.add_argument("--latest", default="docs/data/latest.json")
    a = ap.parse_args()
    prods = json.load(open(a.latest))["products"]
    tracked = [p["sku"] for p in prods]
    names = {p["sku"]: (p.get("name") or "").lower() for p in prods}
    s = requests.Session()
    member, size, fails = {}, {}, []
    for tier, table in ((0, T), (1, GENERIC)):
        for typ, paths in table.items():
            for path in paths:
                try:
                    sk = category_skus(path, s)
                except Exception as e:
                    fails.append(f"{path}: {e}"[:120]); continue
                size[path] = len(sk)
                for x in sk:
                    member.setdefault(x, []).append((tier, len(sk), typ))
    if len(fails) > 10 or not member:
        print(f"too many category pages failed ({len(fails)}), keeping the old types.json"); print("\n".join(fails[:10]))
        return 0
    out = {x: min(c)[2] for x, c in member.items()}  # every product in a category (Thin descriptions lists the whole store)
    for sku in tracked:
        c = member.get(sku)
        out[sku] = min(c)[2] if c else next((t for rx, t in NAME_RULES if re.search(rx, names[sku])), "Other")
    old = {}
    try: old = json.load(open(a.out)).get("types", {})
    except Exception: pass
    if fails:  # a page that failed this week: keep last week's type
        for sku, t in old.items():
            out.setdefault(sku, t)
    for sku, t in out.items():
        if t == "Other" and old.get(sku) and old[sku] != "Other" and fails:
            out[sku] = old[sku]
    Path(a.out).write_text(json.dumps({"updated_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()), "types": out}, ensure_ascii=False, separators=(",", ":")))
    from collections import Counter
    print(f"types: {len(out)} products ({sum(1 for x in tracked if out.get(x) != 'Other')} of {len(tracked)} tracked typed), {len(fails)} category pages failed"); print(Counter(out.values()).most_common())
    return 0


if __name__ == "__main__":
    sys.exit(main())

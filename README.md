# Toolforce Competitor Undercut Dashboard

Daily check of toolforce.ie's best sellers against Munster Auto, THMP and Carey Tools.
Flags every product a competitor sells cheaper, by how much, and your margin if you match.
No server, no AI, no monthly cost.

How it runs: GitHub Actions runs `scraper/run.py` every hour, saves the results to
`docs/data/latest.json`, and GitHub Pages serves `docs/` as the dashboard.

Data privacy: price data is only ever committed encrypted (`docs/data/*.json.enc`,
AES-256-GCM, key from the `DATA_PASS` repo secret via PBKDF2). The workflow runs
`python scraper/crypt.py decrypt-all` before the scraper and `encrypt-all` after it;
plaintext `*.json` files are gitignored. The dashboard decrypts in the browser with
the password typed at the login screen.

## Setup (about 15 minutes)

### 1. Put the code on GitHub
1. Create a **private** repo on github.com (e.g. `toolforce-undercut`).
2. Upload everything in this folder (keep the `.github` folder).

### 2. Your products: nothing to do
The script reads toolforce.ie's own best sellers and live prices straight from the
public site (`top_sellers` in `config.yaml` sets how many, default 40). No API key needed.

### 3. First run
Actions tab > "Check competitor prices" > Run workflow. Takes a few minutes.
After that it runs every 3 hours on its own (about 1,200 of the 2,000 free Actions minutes a month).

### 4. Host the dashboard free on Cloudflare Pages
1. dash.cloudflare.com > Workers & Pages > Create > Pages > Connect to Git > pick the repo.
2. Framework preset: None. Build command: (leave empty). Build output directory: `docs`.
3. Deploy. Every run's commit redeploys automatically.
4. Lock it to staff: Cloudflare Zero Trust > Access > Applications > add the Pages URL,
   allow only @toolforce.ie emails (free up to 50 users).

## Tuning
- `config.yaml`: number of top sellers, VAT handling, minimum gap, competitors.
- Carey Tools' search runs in JavaScript, so add their product links to
  `competitor_urls.csv` (`Carey Tools,<your SKU>,<their product URL>`) for the items you care about.
- Add any Shopify competitor with `type: shopify_suggest`, any BigCommerce one with
  `type: bigcommerce_search`.
- Optional later: add BigCommerce API keys as secrets `BC_STORE_HASH` / `BC_ACCESS_TOKEN` to also get a margin column.

## Notes
- Matching is by exact part number (MPN/SKU/EAN) in the competitor's title, so
  `M18FHIW2F12-0` won't be confused with `M18FHIW2F12-0X`. Products with no part
  number in the competitor's listing show as "Not found".
- GitHub Free gives 2,000 Action minutes a month on private repos; one run uses about 3 to 5.
- The script waits 1.5 s between requests to stay polite to competitor sites.

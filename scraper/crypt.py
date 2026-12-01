"""Encrypt / decrypt the dashboard's data files.

The site is public, so price data is only ever committed encrypted.
Format of every X.json.enc: base64( iv[12] || AES-256-GCM(gzip(json)) ).
Key = PBKDF2-HMAC-SHA256(password, salt, 300000 iterations, 32 bytes).
The salt is public, in docs/data/salt.json. The password comes from the
DATA_PASS environment variable (a repo secret in Actions).

  python scraper/crypt.py decrypt-all        every *.json.enc -> plaintext *.json
  python scraper/crypt.py encrypt-all        every plaintext *.json -> *.json.enc
  python scraper/crypt.py decrypt FILE.json.enc
  python scraper/crypt.py encrypt FILE.json

Plaintext *.json files are gitignored (except salt.json) and must never be
committed. encrypt skips a file whose content has not changed, so unchanged
files do not churn a new commit every hour.
"""
from __future__ import annotations

import base64
import gzip
import json
import os
import sys
from pathlib import Path

from cryptography.hazmat.primitives import hashes
from cryptography.hazmat.primitives.ciphers.aead import AESGCM
from cryptography.hazmat.primitives.kdf.pbkdf2 import PBKDF2HMAC

ROOT = Path(__file__).resolve().parent.parent
DATA = ROOT / "docs" / "data"
SALT_FILE = DATA / "salt.json"
ITERS = 300_000


def _salt() -> bytes:
    if not SALT_FILE.exists():
        SALT_FILE.write_text(json.dumps({"salt": base64.b64encode(os.urandom(16)).decode(),
                                         "iter": ITERS, "hash": "SHA-256"}))
    return base64.b64decode(json.loads(SALT_FILE.read_text())["salt"])


_KEY = None


def key() -> AESGCM:
    global _KEY
    if _KEY is None:
        pw = os.environ.get("DATA_PASS", "")
        if not pw:
            sys.exit("DATA_PASS is not set")
        kdf = PBKDF2HMAC(algorithm=hashes.SHA256(), length=32, salt=_salt(), iterations=ITERS)
        _KEY = AESGCM(kdf.derive(pw.encode()))
    return _KEY


def seal(plain: bytes) -> bytes:
    iv = os.urandom(12)
    return base64.b64encode(iv + key().encrypt(iv, gzip.compress(plain, mtime=0), None))


def open_(blob: bytes) -> bytes:
    raw = base64.b64decode(blob)
    out = key().decrypt(raw[:12], raw[12:], None)  # raises InvalidTag on a wrong password
    return gzip.decompress(out) if out[:2] == b"\x1f\x8b" else out


def encrypt(p: Path) -> bool:
    enc = p.with_name(p.name + ".enc")
    plain = p.read_bytes()
    if enc.exists():
        try:
            if open_(enc.read_bytes()) == plain:
                return False
        except Exception:
            pass
    enc.write_bytes(seal(plain))
    return True


def decrypt(enc: Path) -> Path:
    p = enc.with_name(enc.name[:-4])
    p.write_bytes(open_(enc.read_bytes()))
    return p


def plain_files():
    for p in sorted(DATA.glob("*.json")) + sorted(DATA.glob("history/*.json")):
        if p != SALT_FILE:
            yield p


def main(argv):
    cmd = argv[1] if len(argv) > 1 else ""
    if cmd == "encrypt-all":
        n = sum(encrypt(p) for p in plain_files())
        print(f"encrypted {n} changed file(s)")
    elif cmd == "decrypt-all":
        encs = sorted(DATA.glob("*.json.enc")) + sorted(DATA.glob("history/*.json.enc"))
        for e in encs:
            decrypt(e)
        print(f"decrypted {len(encs)} file(s)")
    elif cmd == "encrypt" and len(argv) > 2:
        print("encrypted" if encrypt(Path(argv[2])) else "unchanged", argv[2])
    elif cmd == "decrypt" and len(argv) > 2:
        print("decrypted", decrypt(Path(argv[2])))
    else:
        sys.exit(__doc__)


if __name__ == "__main__":
    main(sys.argv)

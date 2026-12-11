#!/usr/bin/env python3
"""Restore the exact sealed archive from verified raw Git parts."""
import argparse
import hashlib
import json
from pathlib import Path
import tempfile
import zipfile

def main():
    root = Path(__file__).resolve().parent
    m = json.loads((root / "manifest.json").read_text())
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--output", type=Path, default=root / m["archive"])
    args = p.parse_args()
    output = args.output.resolve()
    if output.exists():
        if output.is_file() and hashlib.sha256(output.read_bytes()).hexdigest() == m["sha256"]:
            print("Existing archive already matches SHA-256.")
            return
        raise SystemExit("Refusing to overwrite a different existing file.")
    h = hashlib.sha256()
    n = 0
    tmp = None
    try:
        with tempfile.NamedTemporaryFile(dir=output.parent, prefix=".fm06-", delete=False) as f:
            tmp = Path(f.name)
            for part in m["parts"]:
                b = (root / part["name"]).read_bytes()
                if len(b) != part["bytes"] or hashlib.sha256(b).hexdigest() != part["sha256"]:
                    raise ValueError("Archive part mismatch: " + part["name"])
                if hashlib.sha1(b"blob " + str(len(b)).encode() + b"\0" + b).hexdigest() != part["git_blob_sha"]:
                    raise ValueError("Git blob identity mismatch: " + part["name"])
                f.write(b)
                h.update(b)
                n += len(b)
        if n != m["bytes"] or h.hexdigest() != m["sha256"]:
            raise ValueError("Whole archive mismatch")
        with zipfile.ZipFile(tmp) as z:
            if z.testzip() is not None:
                raise ValueError("ZIP CRC check failed")
        # Exclusive destination creation; never overwrite an existing file.
        import os
        os.link(tmp, output)
        print(f"PASS: {n} bytes, SHA-256 {h.hexdigest()}")
    finally:
        if tmp is not None:
            tmp.unlink(missing_ok=True)

if __name__ == "__main__":
    main()

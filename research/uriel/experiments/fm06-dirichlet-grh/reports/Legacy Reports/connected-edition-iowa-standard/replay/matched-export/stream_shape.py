"""Measure the record count and body digest of a newline-delimited Lean export."""
import argparse
import hashlib
import json
from pathlib import Path


def measure(path):
    body = hashlib.sha256()
    with path.open("rb") as handle:
        header = handle.readline()
        if not header.endswith(b"\n") or not isinstance(json.loads(header), dict):
            raise ValueError("Missing complete metadata record")
        lines = 0
        last = b""
        for chunk in iter(lambda: handle.read(4 * 1024 * 1024), b""):
            body.update(chunk)
            lines += chunk.count(b"\n")
            last = chunk[-1:]
        if last != b"\n":
            raise ValueError("Incomplete final record")
    return {"records_including_header": lines + 1,
            "header_sha256": hashlib.sha256(header).hexdigest(),
            "body_sha256": body.hexdigest()}


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("proof_dir", type=Path)
    args = parser.parse_args()
    records = {label: measure(args.proof_dir / (label + ".ndjson"))
               for label in ("standalone", "bundled")}
    print(json.dumps(records, indent=2))

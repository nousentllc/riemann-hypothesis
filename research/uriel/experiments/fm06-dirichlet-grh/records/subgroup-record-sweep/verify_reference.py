"""Compare the beginning of a scaled run with the original uint16 threshold table."""
import argparse
import gzip
from hashlib import sha256
from pathlib import Path


def compare(directory, reference):
    byte_count = reference.stat().st_size
    if byte_count % 2:
        raise ValueError("invalid little-endian u16 reference")
    last = byte_count // 2 - 1
    blocks = sorted(directory.glob("*.u16le.gz"), key=lambda path: int(path.name.split("-")[0]))
    cursor = 3
    digest = sha256()
    with reference.open("rb") as original:
        beginning = original.read(6)
        if beginning != bytes(6):
            raise ValueError("unexpected reference sentinel values")
        digest.update(beginning)
        for path in blocks:
            lo, hi = map(int, path.name.split(".")[0].split("-"))
            if lo != cursor:
                raise ValueError(f"missing block before {path}")
            data = gzip.decompress(path.read_bytes())
            if len(data) != 2 * (hi - lo + 1):
                raise ValueError(f"wrong block length at {path}")
            end = min(hi, last)
            relevant = data[:2 * (end - lo + 1)]
            if original.read(len(relevant)) != relevant:
                raise ValueError(f"reference mismatch at {path}")
            digest.update(relevant)
            cursor = end + 1
            if end == last:
                break
        if cursor != last + 1 or original.read(1):
            raise ValueError("incomplete reference comparison")
    print(f"Matched all {last - 2:,} thresholds through {last:,}.")
    print(f"Reference SHA-256 (three sentinels followed by all thresholds): {digest.hexdigest()}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("reference", type=Path)
    args = parser.parse_args()
    compare(args.directory, args.reference)


if __name__ == "__main__":
    main()

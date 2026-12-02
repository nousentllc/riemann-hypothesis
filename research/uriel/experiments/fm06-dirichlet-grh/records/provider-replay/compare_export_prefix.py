"""Compare a preserved incomplete stream to the same byte range of a finished export."""
import argparse
import hashlib
import json
from pathlib import Path

from provider_restore import load, write


def compare(preserved, completed, checkpoint, terminal):
    original = load(checkpoint)["streams"]["500"]
    final = load(terminal)
    if final["exit"] != 0 or completed.stat().st_size != final["stream_bytes"]:
        raise ValueError("A terminal stock-export receipt and matching file size are required")
    limit = original["bytes"]
    if preserved.stat().st_size != limit or completed.stat().st_size < limit:
        raise ValueError("Unexpected stream lengths")
    old_hash = hashlib.sha256()
    prefix_hash = hashlib.sha256()
    full_hash = hashlib.sha256()
    first_difference = None
    offset = 0
    with preserved.open("rb") as old, completed.open("rb") as new:
        while offset < limit:
            piece = old.read(min(4 * 1024**2, limit - offset))
            other = new.read(len(piece))
            if not piece or len(other) != len(piece):
                raise ValueError("A stream changed during comparison")
            old_hash.update(piece)
            prefix_hash.update(other)
            full_hash.update(other)
            if first_difference is None and piece != other:
                first_difference = offset + next(i for i, pair in enumerate(zip(piece, other)) if pair[0] != pair[1])
            offset += len(piece)
        for piece in iter(lambda: new.read(4 * 1024**2), b""):
            full_hash.update(piece)
    if old_hash.hexdigest() != original["sha256"] or full_hash.hexdigest() != final["stream_sha256"]:
        raise ValueError("A measured digest differs from its receipt")
    return {
        "preserved_bytes": limit,
        "preserved_sha256": old_hash.hexdigest(),
        "new_prefix_sha256": prefix_hash.hexdigest(),
        "first_differing_byte_zero_based": first_difference,
        "byte_identical_prefix": first_difference is None,
        "final_bytes": final["stream_bytes"],
        "final_sha256": full_hash.hexdigest(),
        "scope": "Byte comparison of two separate stock export attempts. Checker outcomes are recorded separately.",
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("preserved", "completed", "checkpoint", "terminal", "out"):
        parser.add_argument("--" + name, required=True, type=Path)
    args = parser.parse_args()
    record = compare(args.preserved, args.completed, args.checkpoint, args.terminal)
    write(args.out, record)
    print(json.dumps(record, indent=2))

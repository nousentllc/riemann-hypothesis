"""Identify blocks in LLS chunk zero using its pinned integer recurrence."""
import argparse
import json


def locate(starts):
    wanted = set(starts)
    receipts = []
    a, index = 3, 0
    while a < 2**17 and wanted:
        b = min(2**17, a + max(1, a >> 10))
        if a in wanted:
            receipts.append({"chunk": 0, "index_from_zero": index, "start": a, "end_exclusive": b, "width": b - a})
            wanted.remove(a)
        a, index = b, index + 1
    if wanted:
        raise ValueError(f"Requested starts absent from chunk zero: {sorted(wanted)}")
    return receipts


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("starts", type=int, nargs="+")
    args = parser.parse_args()
    print(json.dumps(locate(args.starts), indent=2))


if __name__ == "__main__":
    main()

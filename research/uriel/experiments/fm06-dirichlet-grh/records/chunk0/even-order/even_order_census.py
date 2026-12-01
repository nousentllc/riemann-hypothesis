"""Find explicit two-word proposals for stages with a power-of-two modulus."""

import argparse
from collections import Counter
from itertools import combinations
import json
from math import prod
from pathlib import Path


def scan_proposals(directory):
    counts = Counter()
    checkpoints = []
    for path in sorted(directory.glob("*Lift*.json")):
        for fallback in json.loads(path.read_text()):
            for stage in fallback["stages"]:
                n, m, words = stage["n"], stage["m"], stage["words"]
                if n < 8 or n & (n - 1):
                    continue
                g = next((word for word in words if prod(word) % 8 == 5), None)
                if g is None:
                    g = next(
                        (a + b for a, b in combinations(words, 2) if prod(a) * prod(b) % 8 == 5),
                        None,
                    )
                h = next((word for word in words if prod(word) % 4 == 3), None)
                if g and h:
                    half_order = n // 4
                    assert pow(prod(g), half_order, n) == 1
                    assert pow(prod(g), half_order // 2, n) != 1
                    assert prod(g) % m == 1 % m and prod(h) % m == 1 % m
                counts[f'{stage["method"]}-pair-{bool(g and h)}'] += 1
                if stage["method"] == "checkpoint":
                    checkpoints.append({
                        "q": fallback["q"], "m": m, "n": n, "cutoff": fallback["x"],
                        "g": g, "h": h, "sweeps": stage["sweeps"],
                    })
    return {"role": "numerical proposals", "stages": checkpoints, "counts": dict(counts)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    print(json.dumps(scan_proposals(parser.parse_args().directory), indent=2))


if __name__ == "__main__":
    main()

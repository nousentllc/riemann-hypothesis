"""Cross-check pointwise thresholds using full cyclic logs and Smith normal form."""
import argparse
import csv
import gzip
import json
from pathlib import Path
from random import Random

import numpy as np
from sympy import factorint, kronecker_symbol, primerange

from baseline.check_printed import coordinates, index


def run(directory, results, printed):
    blocks = [(int(row["first"]), int(row["last"]))
              for row in csv.DictReader((results / "blocks.csv").read_text().splitlines())]
    last = blocks[-1][1]
    selected = {int(row["n"]) for path in [printed, Path(__file__).resolve().parent / "baseline/errata-table.csv",
                                          results / "records.csv", results / "high-tail.csv"]
                for row in csv.DictReader(path.read_text().splitlines())}
    # Reproducibly spread checks across all epochs and CRT shapes.
    random = Random(1993)
    for lo in range(10_000_001, last + 1, 10_000_000):
        hi = min(lo + 9_999_999, last)
        selected.update(random.sample(range(lo, hi + 1), 3))
    selected.update((2**29, 3**18, 5**12, 11**8, 576_480_100, 719_999_999, 720_000_000, 720_000_001,
                     7**10, 982_451_653, last - 1, last))
    discriminants = (47_973_864, 313_114_620)
    selected.update(discriminants)
    for n in discriminants:
        selected.update((n - 1, n + 1, 2 * n))
    values = {}
    ordered = sorted(selected)
    remaining = iter(ordered)
    target = next(remaining, None)
    for lo, hi in blocks:
        if target is None:
            break
        if target > hi:
            continue
        if target < lo:
            raise ValueError(f"missing modulus {target}")
        path = directory / f"{lo}-{hi}.u16le.gz"
        block = np.frombuffer(gzip.decompress(path.read_bytes()), dtype="<u2")
        while target is not None and target <= hi:
            values[target] = int(block[target - lo])
            target = next(remaining, None)
    if ordered != list(values):
        raise ValueError("point sample exceeds sweep range")
    evidence = {}
    for n, g in values.items():
        primes = [p for p in primerange(2, g + 1) if n % p]
        if primes[-1] != g:
            raise ValueError(f"bad threshold at {n}")
        diag, columns = coordinates(n, primes)
        below, through = index(diag, columns[:, :-1]), index(diag, columns)
        if below <= 1 or through != 1:
            raise ValueError(f"threshold failed at {n}: indices {below}, {through}")
        record = {"n": n, "G": g, "index_before": below, "index_at": through}
        evidence[n] = record
        if n in discriminants:
            factors = {int(p): int(e) for p, e in factorint(n).items()}
            radicand = n // 4
            assert all(e == 1 for e in factorint(radicand).values())
            radicand = n // 4
            assert all(kronecker_symbol(n, p) == 1 for p in primes[:-1])
            assert kronecker_symbol(n, g) == -1
            record.update(factorization=factors, discriminant=n,
                          units_prime_below=primes[:-1], character_at_threshold=-1)
    print(json.dumps({"pointwise_checks": len(evidence), "seed": 1993,
                      "samples": list(evidence.values())}, indent=2))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path)
    parser.add_argument("results", type=Path)
    parser.add_argument("--printed", type=Path, default=Path("baseline/printed-table.csv"))
    args = parser.parse_args()
    run(args.directory, args.results, args.printed)


if __name__ == "__main__":
    main()

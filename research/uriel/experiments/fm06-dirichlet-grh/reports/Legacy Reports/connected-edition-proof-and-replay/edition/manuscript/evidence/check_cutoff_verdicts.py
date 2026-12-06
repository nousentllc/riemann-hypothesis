"""Compare exact and host-floating base schedules on the published transition corpus.

Usage: python3 check_cutoff_verdicts.py /path/to/unlimited-survey.stdout
"""
import argparse
import csv
import hashlib
import json
import math
import platform
from collections import Counter
from pathlib import Path


def passes_base(n, a):
    if math.gcd(n, a) != 1:
        return False
    odd = n - 1
    squarings = 0
    while odd % 2 == 0:
        odd //= 2
        squarings += 1
    residue = pow(a, odd, n)
    if residue in (1, n - 1):
        return True
    for _ in range(squarings - 1):
        residue = (residue * residue) % n
        if residue == n - 1:
            return True
    return False


def decision(n, bound):
    if n < 3 or n % 2 == 0:
        return n == 2, None
    for base in range(2, min(n - 1, bound) + 1):
        if not passes_base(n, base):
            return False, base
    return True, None


def compare(source, with_oracle):
    raw = source.read_bytes()
    counts = Counter()
    discrepancies = []
    witnesses = Counter()
    example = None
    seen = set()
    oracle = None
    oracle_disagreements = []
    if with_oracle:
        import sympy
        oracle = sympy
    for row in csv.reader(raw.decode().splitlines()):
        n, _, exact = map(int, row)
        if n in seen:
            raise ValueError(f"Repeated input {n}")
        seen.add(n)
        approximate = int(2 * math.log(n)**2)
        if exact == approximate:
            counts["same_cutoff"] += 1
            continue
        direction = "under" if approximate < exact else "over"
        counts[direction] += 1
        accepted, witness = decision(n, exact)
        alternate, alternate_witness = decision(n, approximate)
        if oracle is not None and accepted != bool(oracle.isprime(n)):
            oracle_disagreements.append(n)
        if accepted != alternate:
            discrepancies.append([n, exact, approximate, accepted, alternate])
        if n % 2 == 0:
            counts["even_inputs_with_mismatch"] += 1
        elif accepted:
            counts["odd_accepted_with_mismatch"] += 1
        else:
            counts["odd_rejected_with_mismatch"] += 1
            witnesses[witness] += 1
        if n == 96685482341217:
            example = dict(n=n, exact=exact, host=approximate, first_witness=witness,
                           host_first_witness=alternate_witness)
    return dict(source_sha256=hashlib.sha256(raw).hexdigest(), inputs=len(seen),
                counts=dict(counts), different_decisions=discrepancies,
                first_witnesses_among_odd_rejections=dict(witnesses), example=example,
                oracle=dict(package="sympy", version=oracle.__version__,
                            compared=counts["under"] + counts["over"],
                            disagreements=oracle_disagreements) if oracle is not None else None,
                python=platform.python_version(), os=platform.system(), architecture=platform.machine())


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("survey", type=Path)
    parser.add_argument("--oracle", action="store_true", help="Also check each changed-cutoff input with SymPy.")
    args = parser.parse_args()
    print(json.dumps(compare(args.survey, args.oracle), indent=2))

"""Reproduce the chapter 2 and 13 tables, optionally measuring the installed Lean files."""
import argparse
import csv
from decimal import Decimal, localcontext
import hashlib
import json
import math
from pathlib import Path
import platform

from miller_adapter import exact_bach_cutoff, log_interval

HERE = Path(__file__).resolve().parent
LIMIT = 2**64
EXAMPLES = [(96685482341217, 2074), (8569357659484690477, 3801),
            (13372804019132971549, 3879)]


def cutoff_examples():
    with (HERE / "unlimited-survey.stdout").open() as stream:
        lean = {int(n): (int(terms), int(floor)) for n, terms, floor in csv.reader(stream)}
    examples = []
    for n, level in EXAMPLES:
        floor, certificate = exact_bach_cutoff(n)
        terms = certificate["terms"]
        assert lean[n] == (terms, floor)
        lo, hi = log_interval(n, 64)
        bounds = (2 * lo * lo - level, 2 * hi * hi - level)
        with localcontext() as ctx:
            ctx.prec = 14
            endpoints = [str(Decimal(x.numerator) / Decimal(x.denominator)) for x in bounds]
        examples.append(dict(n=n, level=level, exact_floor=floor, first_terms=terms,
                             signed_gap_endpoints_rounded=endpoints,
                             host_float_floor=int(2 * math.log(n)**2)))
    return examples


def odd_extrema():
    """Rank the nearest odd integer on each side of each certified transition."""
    with (HERE / "transition-map.csv").open() as stream:
        rows = list(csv.DictReader(stream))
    assert [int(row["level"]) for row in rows] == list(range(1, 3936))
    candidates = {"above": [], "below": []}
    with localcontext() as ctx:
        ctx.prec = 78
        for row in rows:
            j = int(row["level"])
            b = int(row["first_at_or_above"])
            assert int(row["last_below"]) == b - 1
            assert int(row["floor_below"]) < j <= int(row["floor_above"])
            first_odd = b if b % 2 else b + 1
            for side, n in [("above", first_odd), ("below", first_odd - 2)]:
                if 2 <= n <= LIMIT:
                    gap = 2 * Decimal(n).ln()**2 - j
                    assert (gap > 0) == (side == "above")
                    candidates[side].append((abs(gap), n, j))
    return {side: dict(n=n, level=j, distance=format(gap, ".12E"))
            for side, items in candidates.items() for gap, n, j in [min(items)]}


def fallback_counts():
    lower, upper = 1024, 131072
    with (HERE / "fallbacks_ge1024.csv").open() as stream:
        rows = [int(row["q"]) for row in csv.DictReader(stream)]
    fallback = set(rows)
    assert len(rows) == len(fallback) and all(lower <= n < upper for n in rows)
    flagged = set(range(lower + (-lower) % 6, upper, 6))
    positives = len(fallback & flagged)
    divisors = [0] * upper
    for d in range(1, upper):
        for n in range(d, upper, d):
            divisors[n] += 1
    records = []
    record = 0
    for n in range(1, upper):
        if divisors[n] > record:
            record = divisors[n]
            if n >= lower:
                records.append(n)
    return dict(interval=[lower, upper], population=upper-lower, fallback=len(rows),
                multiples_of_six=len(flagged), flagged_fallback=positives,
                flagged_other=len(flagged-fallback), unflagged_fallback=len(fallback-flagged),
                unflagged_other=upper-lower-len(flagged|fallback),
                odd_fallback=sorted(n for n in rows if n % 2),
                strict_divisor_records=records, records_in_fallback=len(set(records)&fallback))


def file_identity(path):
    return dict(bytes=path.stat().st_size, sha256=hashlib.sha256(path.read_bytes()).hexdigest())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mathlib-object", type=Path, help="Mathlib/Order/GaloisConnection/Defs.olean")
    parser.add_argument("--fin-object", type=Path, help="Init/Data/Fin/Lemmas.olean")
    args = parser.parse_args()
    result = dict(host=platform.system() + " " + platform.machine(),
                  python=platform.python_version(), cutoff_examples=cutoff_examples(),
                  closest_odd=odd_extrema(), fallback=fallback_counts())
    if args.mathlib_object:
        result["mathlib_public"] = file_identity(args.mathlib_object)
        result["mathlib_private"] = file_identity(args.mathlib_object.with_suffix(".olean.private"))
    if args.fin_object:
        result["core_fin"] = file_identity(args.fin_object)
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()

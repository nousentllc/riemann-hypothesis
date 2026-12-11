#!/usr/bin/env python3
"""Independently bind the twelve exact certificates to the accepted interface.

Uses only Python integers and Fraction. It does not import either numerical
backend. A separate positive-series logarithm calculation verifies x, the
natural cutoff, and the primorial budgets. It checks interval-direction
aggregation from the supplied prime/base enclosures, while their analytic
special-function soundness remains the numerical package's responsibility.
"""
import csv
import hashlib
import json
import math
import re
from fractions import Fraction as Q
from functools import lru_cache
from pathlib import Path

ROOT = Path(__file__).resolve().parent
W09 = ROOT.parent/"accepted-inputs/w09"
NUM = ROOT.parent/"numerical"
INPUTS = W09/"evidence/middle-exact-inputs.csv"
INTERFACE = W09/"evidence/accepted-c5ae/interfaces/W09GlobalEnvelope.lean"
PROVENANCE = W09/"evidence/SOURCE-PROVENANCE.json"
CERTS = NUM/"directed-integer-certificate"
LOG_TERMS = 120


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def bounds(d):
    den = 1 << d["den_pow2"]
    lo, hi = Q(int(d["lo_num"]), den), Q(int(d["hi_num"]), den)
    assert lo <= hi
    return lo, hi


def floor(x):
    return x.numerator // x.denominator


def ceil(x):
    return -floor(-x)


def atanh_log_bounds(z):
    assert 0 <= z <= Q(1, 3)
    z2, power, total = z*z, z, Q(0)
    for j in range(LOG_TERMS):
        total += 2*power/(2*j+1)
        power *= z2
    return total, total+2*power/((2*LOG_TERMS+1)*(1-z2))


@lru_cache(None)
def log_integer(n):
    assert isinstance(n, int) and n >= 1
    q = n.bit_length()-1
    r = Q(n, 1 << q)
    low, high = atanh_log_bounds((r-1)/(r+1))
    l2, h2 = atanh_log_bounds(Q(1, 3))
    return low+q*l2, high+q*h2


def prime_list(y):
    return [p for p in range(2, y+1)
            if all(p % d for d in range(2, math.isqrt(p)+1))]


rows = list(csv.DictReader(INPUTS.read_text().splitlines()))
assert len(rows) == 12
assert all(Q(r["L1"]) == Q(t["L0"]) for r, t in zip(rows, rows[1:]))
assert Q(rows[0]["L0"]) < log_integer(10000001)[0]
assert Q(rows[-1]["L1"]) > 58
assert sha(INPUTS) == sha(NUM/"evidence/middle-exact-inputs.csv")

provenance = json.loads(PROVENANCE.read_text())
assert provenance["pin"] == "c5ae4447953ae134066a84fc8ae36ff696061cf8"
source_entry = next(e for e in provenance["files"]
                    if e["path"] == str(INTERFACE.relative_to(W09)))
assert sha(INTERFACE) == source_entry["sha256"]
assert INTERFACE.stat().st_size == source_entry["bytes"]

pattern = (r"cell(\d+) : ∀ n : ℕ, ([0-9.]+)≤Real\.log \(n:ℝ\)"
           r" → Real\.log \(n:ℝ\)≤([0-9.]+)"
           r" → ¬ generationFails n (\d+)")
fields = {int(i): (lo, hi, int(y)) for i, lo, hi, y
          in re.findall(pattern, INTERFACE.read_text())}
assert len(fields) == 12 and set(fields) == set(range(1, 13))

primes = prime_list(5000)
log3lo, log3hi = log_integer(3)
summaries, manifest = [], {}
for row in rows:
    i = int(row["cell"])
    path = CERTS/f"cell-{i:02d}.json"
    manifest[str(path.relative_to(ROOT.parent))] = sha(path)
    d = json.loads(path.read_text())
    assert d["cell"] == i
    for key in ("L0", "L1", "a"):
        assert d[key] == row[key]
    L0, L1, a = (Q(d[key]) for key in ("L0", "L1", "a"))
    assert 0 < L0 < L1 and 0 < a < Q(1, 2)
    k, y = int(row["k"]), int(row["floor_x"])
    assert (row["L0"], row["L1"], y) == fields[i]
    assert d["k"] == k and d["natural_cutoff"] == y and y >= 1

    xlo, xhi = bounds(d["x"])
    xchecklo, xcheckhi = 2*L0*L0/(log3hi**2), 2*L0*L0/(log3lo**2)
    assert xlo <= xchecklo <= xcheckhi <= xhi
    assert y < xlo <= xhi < y+1 and xlo > 1
    for label, count in (("log_primorial_k", k), ("log_primorial_next", k+1)):
        recorded_lo, recorded_hi = bounds(d[label])
        computed_lo, computed_hi = log_integer(math.prod(primes[:count]))
        assert recorded_lo <= computed_lo <= computed_hi <= recorded_hi
    assert log_integer(math.prod(primes[:k+1]))[0] > L1
    assert bounds(d["log_primorial_next"])[0] > L1

    complete = prime_list(y)
    assert [r["prime"] for r in d["costs"]] == complete
    assert d["prime_count"] == len(complete) and k <= len(complete)
    S, scale = 1 << d["cf"]["den_pow2"], d["scale"]
    assert scale == 10**12
    cflo, cfhi = bounds(d["cf"])
    assert cflo > 0
    nums = []
    for rec in d["costs"]:
        p = rec["prime"]
        Flo, Fhi = bounds(rec["F"])
        s_lo, s_hi = bounds(rec["saving"])
        c1lo, c1hi = bounds(rec["C1"])
        c2lo, c2hi = bounds(rec["C2"])
        assert Flo >= 0 and c1lo > 0 and c2lo > 0 and s_lo > 0
        assert all(rec[key]["den_pow2"] == d["cf"]["den_pow2"]
                   for key in ("F", "saving", "C1", "C2"))
        p_log_lo, p_log_hi = log_integer(p)
        assert s_lo <= cflo*p_log_lo and cfhi*p_log_hi <= s_hi

        if rec["peak_branch"] == "endpoint":
            assert c1lo >= 4*c2hi
            peak_upper = 2*c1hi
        else:
            assert rec["peak_branch"] == "unconstrained_vertex"
            peak_upper = c1hi+2*c2hi+c1hi*c1hi/(8*c2lo)
        independent_paired_upper = min(
            2*Fhi, peak_upper+2*(Fhi-c1lo-c2lo))
        saved_paired_upper = Q(int(rec["paired_upper_dyadic_num"]), S)
        assert saved_paired_upper >= independent_paired_upper
        expected_upper = ceil(scale*max(Fhi, saved_paired_upper-s_lo))
        assert rec["cost_upper_num"] == expected_upper >= 0
        nums.append(expected_upper)

        last, first = rec["last_smoothing_power"], rec["first_excluded_power"]
        power = p
        while power <= y:
            power *= p
        assert power == first and power//p == last
        assert last < xlo <= xhi < first

    tau = d["threshold_num"]
    assert tau >= 0 and tau == sorted(nums, reverse=True)[k-1]
    threshold = k*tau+sum(max(0, u-tau) for u in nums)
    assert threshold == sum(sorted(nums, reverse=True)[:k])
    assert threshold == d["threshold_sum_num"]
    parity_margins = {}
    assert [m["parity"] for m in d["margins"]] == [0, 1]
    for m in d["margins"]:
        blo, bhi = bounds(m["base_upper"])
        lhslo, lhshi = bounds(m["left_after_base_and_log_budget"])
        true_sigma = 1+a
        independent_lhslo = xlo/(true_sigma**2)-bhi-cfhi*L1
        independent_lhshi = xhi/(true_sigma**2)-blo-cflo*L1
        assert lhslo <= independent_lhslo <= independent_lhshi <= lhshi
        assert m["lhs_lower_num"] == floor(lhslo*scale)
        assert m["threshold_upper_num"] == threshold
        margin = m["lhs_lower_num"]-threshold
        assert m["margin_lower_num"] == margin > 0
        parity_margins[str(m["parity"])] = margin

    summaries.append({
        "cell": i, "exact_L0": d["L0"], "exact_L1": d["L1"],
        "exact_a": d["a"], "natural_cutoff": y,
        "x_strict_floor_verified": True, "prime_count": len(complete),
        "prime_factor_budget": k, "threshold_num": tau,
        "threshold_sum_num": threshold, "scale": scale,
        "margin_lower_num_by_parity": parity_margins,
    })

report = {
    "status": "PASS", "date_local": "2026-12-10",
    "scope": (
        "Exact certificate-to-source binding, complete prime enumeration, "
        "independent rational log series for cutoffs and primorial budgets, "
        "safe interval aggregation, all-angle threshold arithmetic, and "
        "all 24 strict rational margins. Not a Lean proof or a replacement "
        "for the numerical special-function enclosure audit."
    ),
    "source_pin": provenance["pin"], "source_url": source_entry["url"],
    "source_sha256": source_entry["sha256"], "input_sha256": sha(INPUTS),
    "input_path_base": "bundle_root",
    "input_files": {
        "middle_csv": INPUTS.relative_to(ROOT.parent).as_posix(),
        "interface": INTERFACE.relative_to(ROOT.parent).as_posix(),
        "source_provenance": PROVENANCE.relative_to(ROOT.parent).as_posix(),
    },
    "script_sha256": sha(Path(__file__)),
    "independent_log_method": "120 positive atanh terms after power-of-two reduction; explicit geometric remainder",
    "cells": summaries, "certificate_sha256": manifest,
    "minimum_even_margin_num": min(r["margin_lower_num_by_parity"]["0"] for r in summaries),
    "minimum_odd_margin_num": min(r["margin_lower_num_by_parity"]["1"] for r in summaries),
    "scale": 10**12,
}
(ROOT/"certificate-binding-check.json").write_text(json.dumps(report, indent=2)+"\n")
print(json.dumps({k:v for k,v in report.items() if k not in ("certificate_sha256",)}, indent=2))

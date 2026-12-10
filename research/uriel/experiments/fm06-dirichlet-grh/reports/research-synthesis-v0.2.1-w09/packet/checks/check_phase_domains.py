"""Reproduce the phase comparisons in W09 v0.2.1, §4.1, at two precisions."""
import json
from hashlib import sha256
from pathlib import Path
from flint import arb as R, ctx

ROOT = Path(__file__).resolve().parents[1]
REF = ROOT / "evidence"
PIN = "cd187bf0cc6ae9d63ccc1fe9d7935f74ec41d39329c85fee7d5bc9e021d71927"


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def compare(row, prime, angle):
    a = R(row["a"])
    x = 2 * R(row["L_lo"])**2 / R(3).log()**2
    ell = x.log()
    lp = R(prime).log()
    K, E = 2 * x.sqrt() / (2*a + 1), x**(-a)
    require(0 < a < 1 and x > prime, "domain")

    def H(d):
        # All terms with exponent a multiple of d.  Sum the two
        # geometric series exactly, then include finite smoothing.
        z = R(prime)**(-d * (1+a))
        value = lp * ((K + E*ell)*z/(1-z) + E*lp*d*z/(1-z)**2)
        j = d
        while R(prime**j) < x:
            value += lp * (R(prime**j)/x)**a * (ell - j*lp)
            j += d
        require(R(prime**j) > x, "undecided power cutoff")
        return value

    d_pi = 2 * (H(1) - H(2))
    if angle == "pi/2":
        test = H(1) + H(2) - 2*H(4)
    elif angle == "2pi/3":
        test = R(3)/2 * (H(1)-H(3))
    else:
        raise ValueError("unregistered phase")
    return {"x": x, "Dpi": d_pi, "Dtheta": test, "difference": test-d_pi}


def main():
    raw = (REF / "cells.json").read_bytes()
    require(sha256(raw).hexdigest() == PIN, "input hash mismatch")
    rows = json.loads(raw)
    reference = json.loads((REF / "phase-counterexamples.json").read_text())
    cases = [(1, 11, "pi/2", "0.261878868144", "0.261878868145"),
             (11, 23, "2pi/3", "1.275885989239", "1.275885989240")]
    require(len(rows) == 12 and len(reference) == len(cases), "unexpected input count")
    for bits in [256, 384]:
        ctx.prec = bits
        for case, saved in zip(cases, reference):
            j, p, theta, lo, hi = case
            row = rows[j-1]
            require(saved["prime"] == p and saved["theta"] == theta, "case mismatch")
            require(row["L_lo"] == saved["L_lo"] and row["a"] == saved["a"], "row mismatch")
            vals = compare(row, p, theta)
            for k, actual in vals.items():
                require(actual.overlaps(R(saved[k])), "incompatible archived enclosure")
            require(0 < R(lo) < vals["difference"] < R(hi), "comparison failed")
            print(f"PASS  {bits} bits  cell {j}  p={p}  {lo} < D({theta}) - D(pi) < {hi}")


if __name__ == "__main__":
    main()

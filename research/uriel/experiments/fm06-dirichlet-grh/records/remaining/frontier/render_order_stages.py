"""Render compact Lean replacements for the largest original chunk-4 local searches."""
import argparse
import json
from math import prod
from pathlib import Path

from probe_order_certificates import prime_divisors


def factors(n):
    result = []
    for p in prime_divisors(n):
        while n % p == 0:
            result.append(p)
            n //= p
    assert n==1
    return result


def nested_mul(values):
    if len(values) == 1:
        return str(values[0])
    return f"{values[0]} * ({nested_mul(values[1:])})"


def render(rows, minimum):
    proofs = []
    cardinalities = {}
    for row in rows:
        q = row["q"]
        for stage in row["stages"]:
            n = stage["n"]
            if n < minimum:
                continue
            parts = factors(n)
            pp = parts[0]
            assert all(p==pp for p in parts)
            size = n-n//pp
            witnesses = [prod(w) % n for w in stage["words"]]
            divs = factors(size)
            good = [a for a in witnesses if all(pow(a,size//p,n)!=1 for p in set(divs))]
            if not good:
                raise ValueError(f"No member has full order for {(q,n)}")
            a = good[0]
            cardinalities[n] = (pp,len(parts)-1,size)
            name = f"reaches_Q{q}_N{n}"
            alternatives = " ∨ ".join(f"p = {p}" for p in divs)
            rules = [f"(Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime {p}))" for p in sorted(set(divs))]
            proofs += [f"theorem {name} : reachesAll {n} {witnesses} = true := by",
                f"  apply reaches_of_primitive_tests (a:={a}) (by decide) (by decide) (by decide)",
                f"  rw [card{n}]",
                "  intro p hp hd",
                f"  have expanded : p ∣ {nested_mul(divs)} := hd",
                f"  have possible : {alternatives} := by",
                f"    simpa only [hp.dvd_mul, {', '.join(rules)}] using expanded",
                f"  rcases possible with {' | '.join('rfl' for p in divs)} <;> decide +kernel",
                f"#print axioms {name}", ""]
    lines = ["import OrderPrimitive", "", "namespace FM06.OrderWitness",
             "open Ankeny.Checker", "set_option maxRecDepth 100000",
             "set_option exponentiation.threshold 4096", ""]
    for n,(pp,prev_exp,size) in sorted(cardinalities.items()):
        lines += [f"private theorem card{n} : Nat.card (ZMod {n})ˣ = {size} := by",
                  "  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]",
                  f"  change Nat.totient ({pp} ^ ({prev_exp} + 1)) = {size}",
                  f"  rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime {pp})]",
                  "  decide", ""]
    return "\n".join([*lines,*proofs,"end FM06.OrderWitness",""])


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("seed_file",type=Path)
    p.add_argument("source",type=Path)
    p.add_argument("--minimum",type=int,default=289)
    args=p.parse_args()
    rows=json.loads(args.seed_file.read_text())
    args.source.write_text(render(rows,args.minimum))


if __name__=="__main__":
    main()

"""Test index-two certificates for the 18 stages that otherwise use mask checkpoints."""
import argparse
from collections import Counter
import json
from math import prod
from pathlib import Path


def choose(n, words):
    residues = [prod(word) % n for word in words]
    b = next(word for word, r in zip(words, residues, strict=True) if r % 4 != 1)
    candidates = words + [first + second for first in words for second in words]
    for a in candidates:
        r = prod(a) % n
        if r % 4 == 1 and pow(r, n//4, n) == 1 and pow(r, n//8, n) != 1:
            return a, b
    raise ValueError(f"No suitable index-two pair modulo {n}")


def render(rows):
    source = ["import Chunk0EvenOrder", "", "namespace FM06.RemainingEven",
              "open Ankeny.Checker FM06.Chunk0.CRT",
              "set_option maxRecDepth 100000", "set_option exponentiation.threshold 4096", ""]
    for n in sorted({s["n"] for s in rows}):
        k = n.bit_length() - 4
        assert n == 2 ** (k + 3)
        source.extend([
            f"private theorem card{n} : Nat.card (ZMod {n})ˣ = 2 * 2 ^ ({k} + 1) := by",
            "  rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]",
            f"  change Nat.totient (2 ^ ({k+2} + 1)) = 2 * 2 ^ ({k} + 1)",
            "  rw [Nat.totient_prime_pow_succ Nat.prime_two]",
            "  decide", "",
        ])
    for row in rows:
        q, n, (a,b) = row["q"], row["n"], row["residues"]
        k = n.bit_length() - 4
        name = f"reaches_Q{q}_N{n}"
        source.extend([
            f"theorem {name} : reachesAll {n} [{a}, {b}] = true :=",
            f"  reaches_of_half_order_tests (a := {a}) (b := {b}) (k := {k})",
            "    (by decide) (by decide) (by decide) (by decide) (by decide)",
            f"    (by decide) (by decide) (by decide) card{n} (by decide +kernel) (by decide +kernel)",
            f"#print axioms {name}", "",
        ])
    return "\n".join([*source, "end FM06.RemainingEven", ""])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("selected", type=Path)
    parser.add_argument("out", type=Path)
    args = parser.parse_args()
    count = Counter()
    rows = []
    for chunk in range(1,4):
        for path in sorted((args.selected/f"chunk{chunk}").glob("RemainingLift*.json")):
            for w in json.loads(path.read_text()):
                for s in w["stages"]:
                    if s["method"] != "checkpoint":
                        continue
                    n, q = s["n"], w["q"]
                    a,b = choose(n,s["words"])
                    assert all(prod(z) % s["m"] == 1 % s["m"] for z in (a,b))
                    rows.append(dict(chunk=chunk,q=q,n=n,m=s["m"],cutoff=w["x"],
                                     old_words=s["words"],order_words=[a,b],
                                     residues=[prod(a)%n,prod(b)%n],old_checkpoints=s["sweeps"]))
                    count[chunk] += 1
    assert dict(count) == {1:7,2:10,3:1}
    args.out.mkdir(parents=True, exist_ok=False)
    (args.out/"half-order-test-inputs.json").write_text(json.dumps(rows,indent=2)+"\n")
    (args.out/"RemainingHalfOrder.lean").write_text(render(rows))
    print(dict(count))


if __name__ == "__main__":
    main()

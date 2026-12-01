"""Render untrusted observed values as independent, checked Lean obligations."""
import ast
from pathlib import Path
import sys


def make_block(observation):
    fields, sums = {}, {}
    for line in observation.splitlines():
        key, _, rest = line.partition(" ")
        if key == "sum":
            q, weight = map(int, rest.split())
            sums[q] = weight
        elif key in {"ps", "weights"}:
            fields[key] = ast.literal_eval(rest)
        else:
            fields[key] = rest
    a, b = map(int, fields["range"].split())
    x = int(fields["x"])
    ps, weights = fields["ps"], fields["weights"]
    assert len(ps) == len(weights) and list(sums) == list(range(a, b))
    assert all(weight < int(fields["bn"]) for weight in sums.values())
    def rat(key):
        num, den = map(int, fields[key].split())
        return f"({num} / {den} : Rat)"
    actual = ", ".join(f"({p},{w})" for p,w in zip(ps, weights))
    data = ", ".join([str(x)] + [rat(key) for key in ("s1","s2","l1","l2","La","Lb","Pc")])
    return f"""import BoundedTable

namespace W03Analytic.Block{a}
open LLS.Check
set_option maxRecDepth 50000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 20000

def primeWitness : List Nat := {ps}
def weightWitness : List (Nat × Nat) := [{actual}]
def dataWitness : BD := ⟨{data}⟩

theorem prime_table : primesL.filter (fun p => decide (p ≤ {x})) = primeWitness := by
  rw [primes_bounded {x} (by decide)]
  decide +kernel

theorem cesaro : cesLo {x} = {rat("Pc")} := by
  rw [ces_cut, prime_table]
  decide +kernel

theorem threshold : (2 * logLo {a} 1024 * logLo {a} 1024).floor.toNat = {x} := by decide +kernel

theorem data_eq : mkBD 1024 {a} {b} = dataWitness := by
  unfold mkBD
  simp only [threshold, show {x} < NP by decide, ite_true, cesaro]
  unfold dataWitness
  congr 1 <;> decide +kernel

theorem weight_table_ok : wListOK dataWitness = true := by
  unfold wListOK
  change ((primesL.filter (fun p => decide (p ≤ {x}))).all _) = true
  rw [prime_table]
  decide +kernel

theorem weights_eq : wList dataWitness = weightWitness := by
  unfold wList
  change (primesL.filter (fun p => decide (p ≤ {x}))).map _ = weightWitness
  rw [prime_table]
  decide +kernel

theorem budget_eq : (Bq dataWitness * (SC : Rat)).floor.toNat = {fields["bn"]} := by decide +kernel

theorem block_ok : blockOK 1024 {a} {b} = true := by
  apply via_divisors {a} {b} dataWitness {fields["bn"]} weightWitness data_eq
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact weight_table_ok
  · exact budget_eq
  · decide +kernel
  · exact weights_eq
  · decide +kernel

#print axioms block_ok
end W03Analytic.Block{a}
"""

def main():
    here = Path(__file__).resolve().parent
    a = int(sys.argv[1])
    (here / f"Block{a}.lean").write_text(make_block((here / f"observe{a}.log").read_text()))


if __name__ == "__main__":
    main()

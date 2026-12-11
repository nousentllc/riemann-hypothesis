import Init

/-!
# Exact integer aggregation for the W09 cell certificates

All fields below are literal natural numbers. A proof of `Valid` verifies only
the finite threshold aggregation, row count, strict integer comparisons, and
recorded gaps. It does not assert primality of row labels, completeness of their
universe, correctness of transcendental enclosures, or a `MiddlePremises` field.
No sorting algorithm is part of the statement: the threshold is an input.
-/

namespace FM06.W09.IntegerCertificate

def scale : Nat := 1000000000000

theorem scale_positive : 0 < scale := by decide

structure Cell where
  k : Nat
  threshold : Nat
  rows : List (Nat × Nat)
  rowCount : Nat
  aggregate : Nat
  lhsEven : Nat
  lhsOdd : Nat
  marginEven : Nat
  marginOdd : Nat

/-- Nat subtraction is the nonnegative excess above the chosen threshold. -/
def thresholdEnvelope (k threshold : Nat) (rows : List (Nat × Nat)) : Nat :=
  k * threshold + (rows.map (fun row => row.2 - threshold)).sum

def Valid (c : Cell) : Prop :=
  c.rows.length = c.rowCount ∧
  thresholdEnvelope c.k c.threshold c.rows = c.aggregate ∧
  c.aggregate < c.lhsEven ∧
  c.aggregate < c.lhsOdd ∧
  c.aggregate + c.marginEven = c.lhsEven ∧
  c.aggregate + c.marginOdd = c.lhsOdd

end FM06.W09.IntegerCertificate

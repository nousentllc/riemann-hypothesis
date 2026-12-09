import RawArithmetic

namespace FM06.Envelope
open FM06.Raw

def eligible (n y p : ℕ) : Bool :=
  primeBit p && (decide (p ≤ y) && (Nat.gcd p n == 1))

/-- Positive certificate: every unit residue has an explicit product
    of eligible primes. Used only as a small reference and endpoint check. -/
def upperCheck (n y : ℕ) (w : ℕ → List ℕ) : Bool :=
  decide (3 ≤ n) && (List.range n).all (fun b =>
    if Nat.gcd b n = 1 then
      (w b).all (eligible n y) && ((w b).prod % n == b)
    else true)

structure LowerData where
  keys : List ℕ
  inverse : ℕ → ℕ
  outsider : ℕ

/-- Negative certificate: a proper subgroup represented by unit residues.
    No trust in the producer's rank or generation verdict. -/
def validUnit (n b : ℕ) : Bool :=
  decide (b < n) && (Nat.gcd b n == 1)

def lowerRows (n : ℕ) (c : LowerData) : Bool :=
  c.keys.all (fun a => validUnit n a &&
    (c.keys.contains (c.inverse a) &&
      (((a * c.inverse a) % n == 1) &&
        c.keys.all (fun b => c.keys.contains ((a*b)%n)))))

def lowerCheck (n y : ℕ) (c : LowerData) : Bool :=
  decide (3 ≤ n) && (c.keys.contains 1 &&
    (lowerRows n c &&
      ((List.range (y+1)).all (fun p =>
        if eligible n y p then c.keys.contains (p%n) else true) &&
        (validUnit n c.outsider && !c.keys.contains c.outsider))))

/-- Every modulus is assigned an actual listed earlier or equal record.
    Check the upper witness at the assigned threshold, and every listed
    endpoint's exact upper/lower witnesses and strict ordering. -/
def envelopeCheck (B : ℕ) (rows : List (ℕ × ℕ))
    (assign : ℕ → ℕ × ℕ) (words : ℕ → ℕ → List ℕ)
    (lower : ℕ → LowerData) : Bool :=
  (List.range (B+1)).all (fun m =>
    if m < 3 then true else
      rows.contains (assign m) &&
      (decide ((assign m).1 ≤ m) && upperCheck m (assign m).2 (words m))) &&
  rows.all (fun r =>
    decide (3 ≤ r.1) && (decide (r.1 ≤ B) && (decide (0 < r.2) &&
      (upperCheck r.1 r.2 (words r.1) &&
        (lowerCheck r.1 (r.2-1) (lower r.1) &&
          rows.all (fun s => if s.1 < r.1 then decide (s.2 < r.2) else true))))))

#print axioms eligible
#print axioms upperCheck
#print axioms validUnit
#print axioms lowerRows
#print axioms lowerCheck
#print axioms envelopeCheck
end FM06.Envelope

import RawArithmetic

namespace FM06.Quadratic
open FM06.Raw

/-- A reference witness for each unit residue b: b is a square times
a word in eligible primes. This is intentionally a small-domain reference,
not the large-scale quadratic enumeration algorithm. -/
structure SquareData where
  root : ℕ → ℕ
  word : ℕ → List ℕ

def eligibleBit (n y p : ℕ) : Bool :=
  primeBit p && (decide (p ≤ y) && (Nat.gcd p n == 1))

def squareRow (n y b : ℕ) (c : SquareData) : Bool :=
  (Nat.gcd (c.root b) n == 1) &&
    ((c.word b).all (eligibleBit n y) &&
      (rawPow (c.root b) 2 n * (c.word b).prod % n == b))

def squareCheck (n y : ℕ) (c : SquareData) : Bool :=
  decide (0 < n) && (List.range n).all (fun b =>
    if Nat.gcd b n = 1 then squareRow n y b c else true)

def squareInterval (B y : ℕ) (cs : ℕ → SquareData) : Bool :=
  (List.range (B+1)).all (fun m =>
    if m < 3 then true else squareCheck m y (cs m))

#print axioms eligibleBit
#print axioms squareRow
#print axioms squareCheck
#print axioms squareInterval
end FM06.Quadratic

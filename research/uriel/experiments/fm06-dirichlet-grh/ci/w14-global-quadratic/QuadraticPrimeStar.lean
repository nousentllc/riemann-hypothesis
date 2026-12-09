import Mathlib

namespace FM06.QuadraticPrimeStar

def primeStar (p : ℕ) : ℤ := (-1 : ℤ) ^ (p/2) * (p : ℤ)

/-- The signed prime factor absorbs the reciprocity sign, including p=q. -/
theorem primeStarOdd (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hp : p ≠ 2) (hq : q ≠ 2) :
    legendreSym q (primeStar p) = legendreSym p q := by
  have hodd : q % 2 = 1 := (Nat.Prime.mod_two_eq_one_iff_ne_two Fact.out).mpr hq
  have hpw : legendreSym q ((-1 : ℤ) ^ (p/2)) =
      legendreSym q (-1) ^ (p/2) :=
    map_pow (legendreSym.hom q) (-1) (p/2)
  have hs : ((-1 : ℤ) ^ (p/2 * (q/2))) ^ 2 = 1 := by
    rw [← pow_mul, Nat.mul_comm _ 2, pow_mul]
    norm_num
  rw [primeStar, legendreSym.mul, hpw, legendreSym.at_neg_one hq,
    ZMod.χ₄_eq_neg_one_pow hodd, ← pow_mul, Nat.mul_comm (q/2) (p/2),
    legendreSym.quadratic_reciprocity' hp hq, ← mul_assoc, ← pow_two, hs, one_mul]

/-- At denominator two the numerator sign does not change chi8. -/
theorem primeStarTwo (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    ZMod.χ₈ (primeStar p : ZMod 8) = legendreSym p 2 := by
  rw [legendreSym.at_two hp]
  simp only [primeStar, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
    Int.cast_natCast, map_mul, map_pow]
  rw [show ZMod.χ₈ (-1 : ZMod 8) = 1 by decide,one_pow,one_mul]

theorem twoSymbolSquare (q : ℕ) [Fact q.Prime] (hq : q ≠ 2) :
    legendreSym q 2 ^ 2 = 1 := by
  have hodd : q%2 = 1 := (Nat.Prime.mod_two_eq_one_iff_ne_two Fact.out).mpr hq
  rw [legendreSym.at_two hq, ZMod.χ₈_nat_eq_if_mod_eight]
  simp only [hodd, Nat.one_ne_zero, if_false]
  split <;> norm_num

theorem fourSymbol (q : ℕ) [Fact q.Prime] (hq : q ≠ 2) :
    legendreSym q 4 = 1 := by
  rw [show (4 : ℤ) = 2*2 by norm_num, legendreSym.mul, ← pow_two]
  exact twoSymbolSquare q hq

theorem minusFourSymbol (q : ℕ) [Fact q.Prime] (hq : q ≠ 2) :
    legendreSym q (-4) = ZMod.χ₄ q := by
  rw [show (-4 : ℤ) = -1*4 by norm_num,legendreSym.mul,
    legendreSym.at_neg_one hq,fourSymbol q hq,mul_one]

theorem eightSymbol (q : ℕ) [Fact q.Prime] (hq : q ≠ 2) :
    legendreSym q 8 = ZMod.χ₈ q := by
  rw [show (8 : ℤ) = 4*2 by norm_num,legendreSym.mul,
    fourSymbol q hq,legendreSym.at_two hq,one_mul]

theorem minusEightSymbol (q : ℕ) [Fact q.Prime] (hq : q ≠ 2) :
    legendreSym q (-8) = ZMod.χ₈' q := by
  rw [show (-8 : ℤ) = 4*(-2) by norm_num,legendreSym.mul,
    fourSymbol q hq,legendreSym.at_neg_two hq,one_mul]

/-- Proof-carrying list indices avoid choosing a prime instance by search. -/
abbrev OddPrime := {p : ℕ // p.Prime ∧ p ≠ 2}

def localSymbol (p : OddPrime) (a : ℤ) : ℤ :=
  letI : Fact p.val.Prime := ⟨p.property.1⟩
  legendreSym p.val a

theorem listOddSymbols (ps : List OddPrime) (q : ℕ) [Fact q.Prime] (hq : q ≠ 2) :
    legendreSym q (ps.map (fun p => primeStar p.val)).prod =
      (ps.map (fun p => localSymbol p q)).prod := by
  induction ps with
  | nil => simp [legendreSym.at_one]
  | cons p ps ih =>
    haveI : Fact p.val.Prime := ⟨p.property.1⟩
    simp only [List.map_cons,List.prod_cons,legendreSym.mul,ih]
    rw [primeStarOdd p.val q p.property.2 hq]
    rfl

theorem listTwoSymbols (ps : List OddPrime) :
    ZMod.χ₈ (((ps.map (fun p => primeStar p.val)).prod : ℤ) : ZMod 8) =
      (ps.map (fun p => localSymbol p 2)).prod := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    haveI : Fact p.val.Prime := ⟨p.property.1⟩
    simp only [List.map_cons,List.prod_cons,Int.cast_mul,map_mul,ih]
    rw [primeStarTwo p.val p.property.2]
    rfl

#print axioms primeStar
#print axioms primeStarOdd
#print axioms primeStarTwo
#print axioms twoSymbolSquare
#print axioms fourSymbol
#print axioms minusFourSymbol
#print axioms eightSymbol
#print axioms minusEightSymbol
#print axioms OddPrime
#print axioms localSymbol
#print axioms listOddSymbols
#print axioms listTwoSymbols
end FM06.QuadraticPrimeStar

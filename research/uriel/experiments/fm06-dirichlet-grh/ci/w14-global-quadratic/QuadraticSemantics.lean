import SignedEnumerator

namespace FM06.QuadraticSemantics
open FM06.Wheel FM06.SignedEnumerator

def signedInteger (s : Bool) (a : ℕ) : ℤ := if s then -(a : ℤ) else a

theorem signedResidueLt (s : Bool) (a p : ℕ) (hp : 0 < p) :
    signedResidue s a p < p := by
  cases s <;> simp [signedResidue, Nat.mod_lt _ hp]

theorem signedResidueCast (s : Bool) (a p : ℕ) [NeZero p] :
    (signedResidue s a p : ZMod p) = (signedInteger s a : ZMod p) := by
  have h : a % p ≤ p := Nat.le_of_lt (Nat.mod_lt _ (Nat.pos_of_ne_zero (NeZero.ne p)))
  cases s <;> simp [signedResidue,signedInteger,ZMod.natCast_mod,Nat.cast_sub h]

theorem squareResidueSpec {p r : ℕ} [NeZero p] (hr : r < p) :
    ((List.range p).any (fun z => z*z % p == r)) = true ↔ IsSquare (r : ZMod p) := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨z,_,hz⟩
    have he := congrArg (fun k : ℕ => (k : ZMod p)) (beq_iff_eq.mp hz)
    exact ⟨(z : ZMod p),by simpa [ZMod.natCast_mod,Nat.cast_mul] using he.symm⟩
  · rintro ⟨z,hz⟩
    refine ⟨z.val,List.mem_range.mpr (ZMod.val_lt z),?_⟩
    apply beq_iff_eq.mpr
    have hc : ((z.val*z.val : ℕ) : ZMod p) = (r : ZMod p) := by
      rw [Nat.cast_mul,ZMod.natCast_zmod_val]
      exact hz.symm
    have hv := congrArg ZMod.val hc
    simpa only [ZMod.val_natCast,Nat.mod_eq_of_lt hr] using hv

theorem oddBitSpec (s : Bool) (a p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    negativeBit s a p = true ↔ legendreSym p (signedInteger s a) = -1 := by
  letI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let r := signedResidue s a p
  have hr : r < p := signedResidueLt s a p (Fact.out : p.Prime).pos
  have hs := squareResidueSpec hr
  have hc := signedResidueCast s a p
  change (if p=2 then _ else (r != 0) && !((List.range p).any (fun z => z*z%p == r))) = true ↔ _
  rw [if_neg hp, legendreSym.eq_neg_one_iff, ← hc]
  change ((r != 0) && !((List.range p).any (fun z => z*z%p == r))) = true ↔
    ¬ IsSquare (r : ZMod p)
  constructor
  · intro h hsq
    have ht := hs.mpr hsq
    rw [ht] at h
    simp at h
  · intro hsq
    have hn : r ≠ 0 := by
      intro h
      apply hsq
      simp [h]
    have hfalse : ((List.range p).any (fun z => z*z%p == r)) = false := by
      cases he : (List.range p).any (fun z => z*z%p == r) with
      | false => rfl
      | true => exact False.elim (hsq (hs.mp he))
    simp [hn,hfalse]

theorem twoBitSpec (s : Bool) (a : ℕ) :
    negativeBit s a 2 = true ↔ ZMod.χ₈ (signedInteger s a : ZMod 8) = -1 := by
  have hc := signedResidueCast s a 8
  rw [← hc]
  let r := signedResidue s a 8
  have hr : r < 8 := signedResidueLt s a 8 (by decide)
  change ((r == 3) || (r == 5)) = true ↔ ZMod.χ₈ (r : ZMod 8) = -1
  have aux (k : ℕ) (hk : k < 8) :
      ((k == 3) || (k == 5)) = true ↔ ZMod.χ₈ (k : ZMod 8) = -1 := by
    interval_cases k <;> decide
  exact aux r hr

theorem squarefreeBitSpec {a : ℕ} (ha : 0 < a) :
    squarefreeBit a = true ↔ Squarefree a := by
  unfold squarefreeBit
  rw [List.all_eq_true]
  constructor
  · intro h
    apply Nat.squarefree_iff_prime_squarefree.mpr
    intro p hp hd
    have hp2 := hp.two_le
    have hpd : p ∣ a := dvd_trans (dvd_mul_right p p) hd
    have hle := Nat.le_of_dvd ha hpd
    have hbit := h p (List.mem_range.mpr (by omega))
    simpa [hp2,hd] using hbit
  · intro h d hd
    by_cases h2 : 2 ≤ d
    · have hnot : ¬ d*d ∣ a := by
        intro hdiv
        have hu := h d hdiv
        have he : d = 1 := Nat.isUnit_iff.mp hu
        omega
      simp [h2,hnot]
    · simp [h2]

/-- The precise natural-magnitude form of the classical fundamental
    discriminant predicate (excluding D=1). -/
def FundamentalShape (s : Bool) (a : ℕ) : Prop :=
  3 ≤ a ∧
    ((a % 2 = 1 ∧ Squarefree a ∧ signedResidue s a 4 = 1) ∨
     (a % 4 = 0 ∧ Squarefree (a/4) ∧
       (signedResidue s (a/4) 4 = 2 ∨ signedResidue s (a/4) 4 = 3)))

theorem fundamentalBitSpec (s : Bool) (a : ℕ) :
    fundamentalBit s a = true ↔ FundamentalShape s a := by
  by_cases ha : 3 ≤ a
  · have hpos : 0 < a := by omega
    by_cases hodd : a % 2 = 1
    · have hn4 : ¬ a%4=0 := by omega
      simp [fundamentalBit,FundamentalShape,ha,hodd,hn4,squarefreeBitSpec hpos]
    · by_cases h4 : a%4=0
      · have hd : 0 < a/4 := by omega
        simp [fundamentalBit,FundamentalShape,ha,hodd,h4,squarefreeBitSpec hd]
      · simp [fundamentalBit,FundamentalShape,ha,hodd,h4]
  · simp [fundamentalBit,FundamentalShape,ha]

#print axioms signedInteger
#print axioms signedResidueLt
#print axioms signedResidueCast
#print axioms squareResidueSpec
#print axioms oddBitSpec
#print axioms twoBitSpec
#print axioms squarefreeBitSpec
#print axioms FundamentalShape
#print axioms fundamentalBitSpec
end FM06.QuadraticSemantics

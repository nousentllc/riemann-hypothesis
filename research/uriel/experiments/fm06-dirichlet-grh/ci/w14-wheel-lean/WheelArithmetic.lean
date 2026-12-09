import Mathlib

namespace FM06.Wheel

/-- Residue information used by every local sign of the wheel. -/
theorem residuePeriod (a W p : ℕ) (hp : p ∣ W) :
    a % W % p = a % p :=
  Nat.mod_mod_of_dvd a hp

def signedResidue (negative : Bool) (a p : ℕ) : ℕ :=
  if negative then (p - a % p) % p else a % p

theorem signedResiduePeriod (negative : Bool) (a W p : ℕ) (hp : p ∣ W) :
    signedResidue negative (a % W) p = signedResidue negative a p := by
  unfold signedResidue
  rw [residuePeriod a W p hp]

/-- Every prefix suppression product divides the complete product.
This theorem needs positive complete product, not just a producer bit. -/
theorem prefixCostLe {a K S B : ℕ} (h : K ∣ S) (hS : 0 < S)
    (hB : a * S ≤ B) : a * K ≤ B :=
  (Nat.mul_le_mul_left a (Nat.le_of_dvd hS h)).trans hB

theorem prefixMagnitudeBound {a K S B : ℕ} (h : K ∣ S) (hK : 0 < K)
    (hS : 0 < S) (hB : a * S ≤ B) : a ≤ B / K :=
  (Nat.le_div_iff_mul_le hK).2 (prefixCostLe h hS hB)

/-- Finite arithmetic progression bounded by the wheel prefix cost.
Zero is excluded even in the zero residue. -/
def wheelCandidates (W r B K : ℕ) : List ℕ :=
  ((List.range ((B / K) / W + 1)).map (fun j => r + W * j)).filter
    (fun a => decide (0 < a ∧ a ≤ B / K))

theorem wheelCandidateComplete {a W K S B : ℕ} (ha : 0 < a)
    (hW : 0 < W) (hK : 0 < K) (hS : 0 < S)
    (hd : K ∣ S) (hB : a * S ≤ B) :
    a ∈ wheelCandidates W (a % W) B K := by
  have hbound := prefixMagnitudeBound hd hK hS hB
  have hq : a / W ≤ (B / K) / W := Nat.div_le_div_right hbound
  have hre : a % W + W * (a / W) = a := Nat.mod_add_div a W
  apply List.mem_filter.mpr
  refine ⟨List.mem_map.mpr ⟨a / W, List.mem_range.mpr (by omega), hre⟩, ?_⟩
  simp [ha, hbound]

theorem wheelCandidateSound {a W r B K : ℕ}
    (h : a ∈ wheelCandidates W r B K) :
    0 < a ∧ a ≤ B / K ∧ ∃ j : ℕ, r + W * j = a := by
  have h' : a ∈ ((List.range ((B / K) / W + 1)).map
      (fun j => r + W * j)).filter (fun a => decide (0 < a ∧ a ≤ B / K)) := h
  obtain ⟨hm,hb⟩ := List.mem_filter.mp h'
  have hab : 0 < a ∧ a ≤ B / K := of_decide_eq_true hb
  obtain ⟨j,_,hj⟩ := List.mem_map.mp hm
  exact ⟨hab.1,hab.2,j,hj⟩

theorem residueBound {a W : ℕ} (hW : 0 < W) : a % W < W := Nat.mod_lt _ hW

theorem positiveControl : wheelCandidates 8 3 31 2 = [3,11] := by decide
theorem zeroResidueControl : wheelCandidates 8 0 31 2 = [8] := by decide
theorem overBudgetControl : 19 ∉ wheelCandidates 8 3 31 2 := by decide
theorem signedResidueControl : signedResidue true 35 8 = 5 := by decide

#print axioms residuePeriod
#print axioms signedResidue
#print axioms signedResiduePeriod
#print axioms prefixCostLe
#print axioms prefixMagnitudeBound
#print axioms wheelCandidates
#print axioms wheelCandidateComplete
#print axioms wheelCandidateSound
#print axioms residueBound
#print axioms positiveControl
#print axioms zeroResidueControl
#print axioms overBudgetControl
#print axioms signedResidueControl

end FM06.Wheel

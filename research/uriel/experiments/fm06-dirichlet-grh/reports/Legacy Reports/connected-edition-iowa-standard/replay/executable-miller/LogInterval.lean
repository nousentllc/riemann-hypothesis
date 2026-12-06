import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

namespace FM06.LogInterval

open Finset

/-- Rational partial sum used by the finite-precision logarithm routine. -/
def term (t : ℚ) (j : ℕ) : ℚ := 2 * t ^ (2*j+1) / (2*j+1)
def lower (t : ℚ) (m : ℕ) : ℚ := ∑ j ∈ range m, term t j
def remainder (t : ℚ) (m : ℕ) : ℚ :=
  2 * t ^ (2*m+1) / ((2*m+1) * (1-t*t))

private noncomputable def realTerm (t : ℝ) (j : ℕ) := 2 * t ^ (2*j+1) / (2*j+1)

private theorem real_series {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) :
    HasSum (realTerm t) (Real.log (1+t) - Real.log (1-t)) := by
  have h := Real.hasSum_log_sub_log_of_abs_lt_one ((abs_of_nonneg h0).trans_lt h1)
  convert h using 1
  funext j
  simp [realTerm, div_eq_mul_inv, mul_comm, mul_assoc]

theorem enclosure {t : ℚ} (h0 : 0 ≤ t) (h1 : t < 1) (m : ℕ) :
    (lower t m : ℝ) ≤ Real.log (1+(t:ℝ)) - Real.log (1-t) ∧
    Real.log (1+(t:ℝ)) - Real.log (1-t) ≤ ((lower t m + remainder t m : ℚ) : ℝ) := by
  let x : ℝ := t
  have x0 : 0 ≤ x := by dsimp [x]; exact_mod_cast h0
  have x1 : x < 1 := by dsimp [x]; exact_mod_cast h1
  have evalL : ((lower t m : ℚ) : ℝ) = ∑ j ∈ range m, realTerm x j := by
    simp [lower, term, realTerm, x]
  have hx2 : x^2 < 1 := by nlinarith
  have hsum := real_series x0 x1
  have tail := (hasSum_nat_add_iff' m).mpr hsum
  let c := 2 * x ^ (2*m+1) / (2*(m:ℝ)+1)
  have geo := (hasSum_geometric_of_lt_one (sq_nonneg x) hx2).mul_left c
  have bound (j : ℕ) : realTerm x (j+m) ≤ c * (x^2)^j := by
    have ex : 2*(j+m)+1 = 2*m+1+2*j := by omega
    unfold realTerm c
    rw [ex, pow_add, ← pow_mul]
    push_cast
    have hd : (0:ℝ) < 2*(m:ℝ)+1 := by positivity
    have hj : 0 < 2*((j:ℝ)+(m:ℝ))+1 := by positivity
    rw [div_mul_eq_mul_div, mul_assoc]
    apply div_le_div_of_nonneg_left (by positivity) hd
    linarith [Nat.cast_nonneg (α:=ℝ) j]
  have hup := hasSum_le bound tail geo
  have hl := sum_le_hasSum (range m) (fun i _ => show 0 ≤ realTerm x i by unfold realTerm; positivity) hsum
  have hrec : ((remainder t m : ℚ) : ℝ) = c * (1 - x ^ 2)⁻¹ := by
    simp [remainder, c, x, div_eq_mul_inv, pow_two, mul_assoc, mul_left_comm, mul_comm]
  rw [Rat.cast_add, evalL, hrec]
  exact ⟨hl, by linarith⟩

#print axioms enclosure

end FM06.LogInterval

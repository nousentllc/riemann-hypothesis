import FM06.InverseObstruction

/-!
Elementary conductor-saving arithmetic for the W09 middle-region argument.

STATUS: source candidate only; this file has not yet been compiled here.
No explicit formula, GRH result, phase bound, or middle-cell exclusion is
asserted. The arithmetic statement is stronger than a mere interface wrapper:
distinct prime divisors of n outside the conductor consume a log budget.
-/

namespace FM06.W09.MiddleArithmetic

open scoped BigOperators

/-- Natural divisibility gives the exact additive logarithmic budget. -/
theorem conductorLogBudget (f n : ℕ) (s : Finset ℕ)
    (hf0 : 0 < f) (hn0 : 0 < n) (hf : f ∣ n)
    (hp : ∀ p ∈ s, p.Prime)
    (hnf : ∀ p ∈ s, ¬ p ∣ f)
    (hpn : ∀ p ∈ s, p ∣ n) :
    Real.log (f : ℝ) + ∑ p ∈ s, Real.log (p : ℝ) ≤ Real.log (n : ℝ) := by
  have hd : f * (∏ p ∈ s, p) ∣ n :=
    (FM06.Obstruction.cost_product_dvd_iff f n s hp hnf).mpr ⟨hf, hpn⟩
  have hfR : 0 < (f : ℝ) := by exact_mod_cast hf0
  have hprodR : 0 < ∏ p ∈ s, (p : ℝ) :=
    Finset.prod_pos fun p hps => by exact_mod_cast (hp p hps).pos
  have hleCast : ((f * (∏ p ∈ s, p) : ℕ) : ℝ) ≤ (n : ℝ) :=
    Nat.cast_le.mpr (Nat.le_of_dvd hn0 hd)
  have hle : (f : ℝ) * (∏ p ∈ s, (p : ℝ)) ≤ (n : ℝ) := by
    simpa only [Nat.cast_mul, Nat.cast_prod] using hleCast
  have hlog := Real.log_le_log (mul_pos hfR hprodR) hle
  rw [Real.log_mul (ne_of_gt hfR) (ne_of_gt hprodR)] at hlog
  rw [Real.log_prod (fun p hps => by
    exact_mod_cast (hp p hps).ne_zero)] at hlog
  exact hlog

/-- The weighted saving used by a nonnegative conductor coefficient. -/
theorem conductorSaving (f n : ℕ) (s : Finset ℕ) (c : ℝ)
    (hf0 : 0 < f) (hn0 : 0 < n) (hf : f ∣ n)
    (hp : ∀ p ∈ s, p.Prime)
    (hnf : ∀ p ∈ s, ¬ p ∣ f)
    (hpn : ∀ p ∈ s, p ∣ n) (hc : 0 ≤ c) :
    c * Real.log (f : ℝ) ≤
      c * Real.log (n : ℝ) - ∑ p ∈ s, c * Real.log (p : ℝ) := by
  have h := mul_le_mul_of_nonneg_left
    (conductorLogBudget f n s hf0 hn0 hf hp hnf hpn) hc
  rw [mul_add, Finset.mul_sum] at h
  linarith

/-- The obstruction cost itself has a logarithmic budget. -/
theorem obstructionCostLogBudget {f n y : ℕ}
    (χ : DirichletCharacter ℂ f) (hf0 : 0 < f) (hn0 : 0 < n)
    (hd : FM06.Obstruction.obstructionCost f y χ ∣ n) :
    Real.log (f : ℝ) +
      ∑ p ∈ FM06.Obstruction.suppressed f y χ, Real.log (p : ℝ)
      ≤ Real.log (n : ℝ) := by
  classical
  let s := FM06.Obstruction.suppressed f y χ
  have hp : ∀ p ∈ s, p.Prime := fun p h =>
    (FM06.Obstruction.mem_suppressed_iff.mp h).1
  have hnf : ∀ p ∈ s, ¬ p ∣ f := by
    intro p h
    have hz := (FM06.Obstruction.mem_suppressed_iff.mp h).2.2.1
    have hu : IsUnit (p : ZMod f) := MulChar.apply_ne_zero_iff.mp hz
    exact (hp p h).coprime_iff_not_dvd.mp
      ((ZMod.isUnit_iff_coprime p f).mp hu)
  have hd' : f * (∏ p ∈ s, p) ∣ n := hd
  obtain ⟨hf, hpn⟩ :=
    (FM06.Obstruction.cost_product_dvd_iff f n s hp hnf).mp hd'
  exact conductorLogBudget f n s hf0 hn0 hf hp hnf hpn

end FM06.W09.MiddleArithmetic

#check FM06.W09.MiddleArithmetic.conductorLogBudget
#print axioms FM06.W09.MiddleArithmetic.conductorLogBudget
#check FM06.W09.MiddleArithmetic.conductorSaving
#print axioms FM06.W09.MiddleArithmetic.conductorSaving
#check FM06.W09.MiddleArithmetic.obstructionCostLogBudget
#print axioms FM06.W09.MiddleArithmetic.obstructionCostLogBudget

import LLS.Analytic.Log.Perron
import Mathlib.Algebra.Order.Floor.Semiring

/-!
# Real-cutoff logarithmic Perron formula

Direct extension of the accepted `LLS.LogAux.perron_log_weighted` proof from a natural
cutoff to a positive real cutoff. The analytic kernels and integral interchange are
unchanged. A bracketed-cutoff theorem isolates the finite-support argument; the final
theorem takes its bracket from `Nat.floor`. Integral endpoints have logarithmic weight zero.
-/

namespace FM06.W09.RealPerron

open Complex MeasureTheory Set Filter Topology LLS.LogAux
open scoped Classical

lemma term_mul_lkern_real (a : ℕ → ℂ) (t x : ℝ) (hx : 0 ≤ x) (n : ℕ) :
    LSeries.term a ((2 : ℂ) + t * I) n * lkern x t
      = if n = 0 then 0 else a n * lkern (x / n) t := by
  rw [LSeries.term_def]
  split_ifs with hn
  · simp
  · unfold lkern
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
    have hnc : (n : ℂ) ^ ((2 : ℂ) + t * I) ≠ 0 := by
      rw [cpow_ne_zero_iff]; left; exact_mod_cast hn
    rw [ofReal_div, div_eq_mul_inv (x : ℂ), ← ofReal_inv, mul_cpow_ofReal_nonneg
      hx (by positivity), ofReal_inv, inv_cpow_ofReal_nonneg hn0.le, ofReal_natCast]
    field_simp

theorem perron_log_weighted_real_of_bracket (a : ℕ → ℂ) (ha : Summable fun n : ℕ => ‖a n‖ / (n : ℝ) ^ (2 : ℝ))
    (x : ℝ) (hx : 0 < x) (N : ℕ) (hNx : (N : ℝ) ≤ x) (hxN : x < (N : ℝ) + 1) :
    ∑ n ∈ Finset.range (N + 1), a n * (Real.log (x / n) : ℂ)
      = (1 / (2 * Real.pi)) * ∫ t : ℝ, LSeries a ((2 : ℂ) + t * I) * lkern x t := by
  set C := ∫ t : ℝ, ‖1 / ((2 : ℂ) + t * I) ^ 2‖ with hC
  have hC0 : 0 ≤ C := integral_nonneg fun _ => norm_nonneg _
  have hpos : ∀ n : ℕ, n ≠ 0 → (0 : ℝ) < x / n := fun n hn =>
    div_pos hx (Nat.cast_pos.2 (Nat.pos_of_ne_zero hn))
  let G : ℕ → ℝ → ℂ := fun n t => if n = 0 then 0 else a n * lkern (x / n) t
  have hG_int : ∀ n, Integrable (G n) := by
    intro n
    by_cases hn : n = 0
    · simp only [G, hn, ↓reduceIte]; exact integrable_zero _ _ _
    · simp only [G, hn, ↓reduceIte]; exact (integrable_lkern (hpos n hn)).const_mul _
  have hG_norm : ∀ n, ∫ t, ‖G n t‖ = if n = 0 then 0 else ‖a n‖ * ((x / n) ^ (2 : ℝ) * C) := by
    intro n
    by_cases hn : n = 0
    · simp [G, hn]
    · simp only [G, hn, ↓reduceIte, norm_mul]
      rw [integral_const_mul]
      simp_rw [norm_lkern _ _ (hpos n hn)]
      rw [integral_const_mul]
  have hsum : Summable fun n => ∫ t, ‖G n t‖ := by
    refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun _ => norm_nonneg _)
      (fun n => ?_) (ha.mul_left (x ^ (2 : ℝ) * C))
    rw [hG_norm]
    split_ifs with hn
    · have : 0 ≤ ‖a n‖ / (n : ℝ) ^ (2 : ℝ) := div_nonneg (norm_nonneg _) (by positivity)
      positivity
    · rw [Real.div_rpow hx.le (Nat.cast_nonneg n)]
      apply le_of_eq
      ring
  have hfun : (fun t : ℝ => LSeries a ((2 : ℂ) + t * I) * lkern x t) = fun t => ∑' n, G n t := by
    funext t
    rw [LSeries, ← tsum_mul_right]
    congr 1
    funext n
    exact term_mul_lkern_real a t x hx.le n
  have hGint : ∀ n, ∫ t, G n t = if n = 0 then 0 else
      a n * (2 * Real.pi * ((if 1 ≤ x / n then Real.log (x / n) else 0 : ℝ) : ℂ)) := by
    intro n
    by_cases hn : n = 0
    · simp [G, hn]
    · simp only [G, hn, ↓reduceIte]
      rw [integral_const_mul]
      have h := perron_log _ (hpos n hn)
      have hpi : (2 * (Real.pi : ℂ)) ≠ 0 :=
        mul_ne_zero two_ne_zero (ofReal_ne_zero.2 Real.pi_pos.ne')
      congr 1
      have : ∫ t, lkern (x / n) t = ∫ t : ℝ, ((x / n : ℝ) : ℂ) ^ ((2 : ℂ) + t * I) /
          ((2 : ℂ) + t * I) ^ 2 := rfl
      rw [this, ← h, ← mul_assoc, mul_one_div_cancel hpi, one_mul]
  rw [hfun, ← integral_tsum_of_summable_integral_norm hG_int hsum]
  simp_rw [hGint]
  rw [tsum_eq_sum (s := Finset.range (N + 1)), Finset.mul_sum]
  · refine Finset.sum_congr rfl fun n hn => ?_
    rw [Finset.mem_range] at hn
    by_cases hn0 : n = 0
    · subst hn0; simp
    have hle : 1 ≤ x / n := by
      rw [one_le_div (Nat.cast_pos.2 (by omega))]
      exact (show (n : ℝ) ≤ N by exact_mod_cast (show n ≤ N by omega)).trans hNx
    simp only [hn0, hle, ↓reduceIte]
    have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_pos.ne'
    field_simp
  · intro n hn
    rw [Finset.mem_range] at hn
    have hn0 : n ≠ 0 := by omega
    simp only [hn0, ↓reduceIte]
    have hlt : ¬ 1 ≤ x / n := by
      rw [not_le, div_lt_one (Nat.cast_pos.2 (by omega))]
      exact hxN.trans_le (show (N : ℝ) + 1 ≤ n by exact_mod_cast (show N + 1 ≤ n by omega))
    simp [hlt]

/-- Logarithmic Perron at every positive real cutoff. -/
theorem perron_log_weighted_real (a : ℕ → ℂ)
    (ha : Summable fun n : ℕ => ‖a n‖ / (n : ℝ) ^ (2 : ℝ))
    (x : ℝ) (hx : 0 < x) :
    ∑ n ∈ Finset.range (Nat.floor x + 1), a n * (Real.log (x / n) : ℂ)
      = (1 / (2 * Real.pi)) * ∫ t : ℝ,
          LSeries a ((2 : ℂ) + t * I) * lkern x t := by
  exact perron_log_weighted_real_of_bracket a ha x hx (Nat.floor x)
    (Nat.floor_le hx.le) (Nat.lt_floor_add_one x)

end FM06.W09.RealPerron

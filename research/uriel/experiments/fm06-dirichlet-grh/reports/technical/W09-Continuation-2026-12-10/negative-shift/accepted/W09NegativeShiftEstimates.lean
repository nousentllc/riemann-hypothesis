import LLS.Analytic.Log.Identity

/-!
# Elementary estimates for the W09 negative shift

The controlling twelve smoothing parameters satisfy `0 < a < 1 / 2`.
These estimates support a future use of shift `tau = -a`; they do not
establish an explicit formula, summability of a zero family, or a middle cell.

The critical-line condition is an explicit hypothesis on a complex number.
No Dirichlet-character or GRH proposition is asserted by this module.
-/

namespace FM06.W09.NegativeShift

open Complex MeasureTheory

/-- The safe contour and geometry of a critical-line point after shifting by `a`. -/
theorem zeroGeometry {a : ℝ} (ha0 : 0 < a) (haHalf : a < 1 / 2)
    {ρ : ℂ} (hρ : ρ.re = 1 / 2) :
    1 < 2 - a ∧
    (ρ + (a : ℂ)).re < 1 ∧
    ρ + (a : ℂ) ≠ 0 ∧
    ‖ρ‖ ≤ ‖ρ + (a : ℂ)‖ := by
  have hre : (ρ + (a : ℂ)).re = 1 / 2 + a := by
    simp only [add_re, ofReal_re, hρ]
  refine ⟨by linarith, by rw [hre]; linarith, ?_, ?_⟩
  · intro hz
    have hzre : (1 / 2 : ℝ) + a = 0 := by
      simpa only [add_re, ofReal_re, hρ, zero_re] using congrArg Complex.re hz
    linarith
  · rw [Complex.norm_def, Complex.norm_def]
    apply Real.sqrt_le_sqrt
    rw [Complex.normSq_apply, Complex.normSq_apply]
    simp only [add_re, ofReal_re, add_im, ofReal_im, add_zero, hρ]
    nlinarith

/-- Both parity choices give nonzero gamma points; the positive-index tail
has norm at least its index. The `k = 0` instance is the separate finite head. -/
theorem gammaGeometry {a : ℝ} (ha0 : 0 < a) (haHalf : a < 1 / 2)
    (κ : ℕ) (hκ : κ = 0 ∨ κ = 1) (k : ℕ) :
    ((a : ℂ) - ((2 * k + κ : ℕ) : ℂ)).re < 1 ∧
    (a : ℂ) - ((2 * k + κ : ℕ) : ℂ) ≠ 0 ∧
    (1 ≤ k → (k : ℝ) ≤ ‖(a : ℂ) - ((2 * k + κ : ℕ) : ℂ)‖) := by
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hκ0 : (0 : ℝ) ≤ κ := Nat.cast_nonneg κ
  have hre : ((a : ℂ) - ((2 * k + κ : ℕ) : ℂ)).re =
      a - (2 * (k : ℝ) + (κ : ℝ)) := by
    rw [sub_re, ofReal_re, natCast_re]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  refine ⟨by rw [hre]; linarith, ?_, ?_⟩
  · intro hz
    have hzre : a - (2 * (k : ℝ) + (κ : ℝ)) = 0 := by
      simpa only [hre, zero_re] using congrArg Complex.re hz
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst k
      rcases hκ with rfl | rfl <;> norm_num at hzre <;> linarith
    · have hk1 : (1 : ℝ) ≤ k := by
        exact_mod_cast (show 1 ≤ k from hk)
      linarith
  · intro hk
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hnorm := Complex.abs_re_le_norm ((a : ℂ) - ((2 * k + κ : ℕ) : ℂ))
    rw [hre, abs_of_neg (by linarith)] at hnorm
    linarith

/-- One existing domination constant applies to both shifted families.
This is an application of the accepted pair estimate, not a new family
summability theorem or an explicit-formula identity. -/
theorem pairDomination :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ x : ℝ, 0 < x → ∀ a : ℝ, 0 < a → a < 1 / 2 →
        ∀ ρ : ℂ, ρ.re = 1 / 2 →
          (∫ t : ℝ, ‖LLS.LogAux.lpair x (ρ + (a : ℂ)) t‖) ≤
            C * x ^ (2 : ℝ) / ‖ρ + (a : ℂ)‖ ^ (1 + 1 / 2 : ℝ)) ∧
      (∀ x : ℝ, 0 < x → ∀ a : ℝ, 0 < a → a < 1 / 2 →
        ∀ κ : ℕ, (κ = 0 ∨ κ = 1) → ∀ k : ℕ,
          (∫ t : ℝ, ‖LLS.LogAux.lpair x
            ((a : ℂ) - ((2 * k + κ : ℕ) : ℂ)) t‖) ≤
            C * x ^ (2 : ℝ) /
              ‖(a : ℂ) - ((2 * k + κ : ℕ) : ℂ)‖ ^ (1 + 1 / 2 : ℝ)) := by
  obtain ⟨C, hC0, hC⟩ := LLS.LogAux.integral_norm_lpair_le
  refine ⟨C, hC0, ?_, ?_⟩
  · intro x hx a ha0 haHalf ρ hρ
    obtain ⟨_, hre, hne, _⟩ := zeroGeometry ha0 haHalf hρ
    exact hC x hx (ρ + (a : ℂ)) hre hne
  · intro x hx a ha0 haHalf κ hκ k
    obtain ⟨hre, hne, _⟩ := gammaGeometry ha0 haHalf κ hκ k
    exact hC x hx ((a : ℂ) - ((2 * k + κ : ℕ) : ℂ)) hre hne

end FM06.W09.NegativeShift

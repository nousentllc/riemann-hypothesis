import Erdos985.Analytic.ExplicitFormula.StepA

/-! # Logarithmic derivative factorization in the first negative strip

The strip `-1 < re s < 0` avoids every parity-dependent gamma pole.
For a primitive nonprincipal character, completed-L nonvanishing here follows
from the accepted unconditional open critical strip theorem. No GRH premise
is needed for this factorization.

This source is a candidate pending compilation and theorem audit.
-/

namespace FM06.W09.NegativeShift

open Complex Erdos985 Erdos985.Analytic
open scoped Classical

theorem hasDerivAt_Gamma_of_nonpole {w : ℂ}
    (hw : ∀ m : ℕ, w ≠ -(m : ℂ)) :
    HasDerivAt Gamma (Gamma w * digamma w) w := by
  have hd : DifferentiableAt ℂ Gamma w := differentiableAt_Gamma w hw
  convert hd.hasDerivAt using 1
  rw [digamma_def, logDeriv_apply, mul_div_cancel₀ _ (Gamma_ne_zero hw)]

theorem hasDerivAt_GammaReal_of_nonpole {w : ℂ}
    (hw : ∀ m : ℕ, w / 2 ≠ -(m : ℂ)) :
    HasDerivAt Gammaℝ (Gammaℝ w * (-(1 / 2) * (Real.log Real.pi : ℂ)
      + (1 / 2) * digamma (w / 2))) w := by
  have h1 : HasDerivAt (fun z : ℂ => -z / 2) (-1 / 2) w := by
    simpa using ((hasDerivAt_id w).neg.div_const 2)
  have h2 := h1.const_cpow (c := (Real.pi : ℂ))
    (Or.inl (by exact_mod_cast Real.pi_ne_zero))
  have h3 : HasDerivAt (fun z : ℂ => z / 2) (1 / 2) w := by
    simpa using (hasDerivAt_id w).div_const 2
  have h4 := (hasDerivAt_Gamma_of_nonpole hw).comp w h3
  have h5 := h2.mul h4
  have hlog : Complex.log (Real.pi : ℂ) = (Real.log Real.pi : ℂ) :=
    (ofReal_log Real.pi_pos.le).symm
  convert h5 using 1
  · rfl
  · rw [hlog, Gammaℝ_def]; simp only [Function.comp_apply]; ring

theorem gammaReal_ne_zero_of_nonpole {w : ℂ}
    (hw : ∀ m : ℕ, w / 2 ≠ -(m : ℂ)) : Gammaℝ w ≠ 0 := by
  rw [Gammaℝ_def]
  apply mul_ne_zero
  · simp [Real.pi_ne_zero]
  · exact Gamma_ne_zero hw

theorem half_nonpole_negativeStrip {s : ℂ} (hs1 : -1 < s.re) (hs0 : s.re < 0) :
    ∀ m : ℕ, s / 2 ≠ -(m : ℂ) := by
  intro m hm
  have hre : s.re / 2 = -(m : ℝ) := by
    simpa using congrArg Complex.re hm
  by_cases hm0 : m = 0
  · subst m
    norm_num at hre
    linarith
  · have hm1 : 1 ≤ m := by omega
    have hm1r : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    linarith

variable {N : ℕ} [NeZero N]

theorem hasDerivAt_gammaFactor_negativeStrip (χ : DirichletCharacter ℂ N)
    {s : ℂ} (hs1 : -1 < s.re) (hs0 : s.re < 0) :
    HasDerivAt (DirichletCharacter.gammaFactor χ)
      (DirichletCharacter.gammaFactor χ s * gammaLogDeriv χ s) s := by
  classical
  by_cases he : χ.Even
  · have hfun : DirichletCharacter.gammaFactor χ = Gammaℝ :=
      funext he.gammaFactor_def
    rw [hfun]
    convert hasDerivAt_GammaReal_of_nonpole (half_nonpole_negativeStrip hs1 hs0) using 2
    simp [gammaLogDeriv, parity, he]
  · have hfun : DirichletCharacter.gammaFactor χ = fun z => Gammaℝ (z + 1) := by
      funext z
      simp [DirichletCharacter.gammaFactor, he]
    rw [hfun]
    have h := (StepAAux.hasDerivAt_Gammaℝ (w := s + 1)
      (by simp; linarith)).comp s ((hasDerivAt_id s).add_const 1)
    convert h using 1
    · rfl
    · simp [gammaLogDeriv, parity, he]

theorem gammaFactor_ne_zero_negativeStrip (χ : DirichletCharacter ℂ N)
    {s : ℂ} (hs1 : -1 < s.re) (hs0 : s.re < 0) :
    DirichletCharacter.gammaFactor χ s ≠ 0 := by
  classical
  by_cases he : χ.Even
  · rw [he.gammaFactor_def]
    exact gammaReal_ne_zero_of_nonpole (half_nonpole_negativeStrip hs1 hs0)
  · simp only [DirichletCharacter.gammaFactor, he, ite_false]
    exact Gammaℝ_ne_zero_of_re_pos (by simp; linarith)

theorem completedLFunction_ne_zero_negativeStrip
    {χ : DirichletCharacter ℂ N} (hprim : χ.IsPrimitive) (hχ : χ ≠ 1)
    {s : ℂ} (hs0 : s.re < 0) : DirichletCharacter.completedLFunction χ s ≠ 0 := by
  intro hz
  have hpos := (completedLFunction_zero_re_mem hprim hχ hz).1
  linarith

theorem LFunction_ne_zero_negativeStrip
    {χ : DirichletCharacter ℂ N} (hprim : χ.IsPrimitive) (hχ : χ ≠ 1)
    {s : ℂ} (hs1 : -1 < s.re) (hs0 : s.re < 0) :
    DirichletCharacter.LFunction χ s ≠ 0 := by
  have hsne : s ≠ 0 := fun h => by
    rw [h] at hs0
    simp at hs0
  rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ s (Or.inl hsne)]
  exact div_ne_zero (completedLFunction_ne_zero_negativeStrip hprim hχ hs0)
    (gammaFactor_ne_zero_negativeStrip χ hs1 hs0)

theorem logDeriv_LFunction_eq_negativeStrip
    {χ : DirichletCharacter ℂ N} (hprim : χ.IsPrimitive) (hχ : χ ≠ 1)
    {s : ℂ} (hs1 : -1 < s.re) (hs0 : s.re < 0) :
    deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s
      = deriv (DirichletCharacter.completedLFunction χ) s
          / DirichletCharacter.completedLFunction χ s - gammaLogDeriv χ s := by
  have hL := LFunction_ne_zero_negativeStrip hprim hχ hs1 hs0
  have hγ := gammaFactor_ne_zero_negativeStrip χ hs1 hs0
  have hev : DirichletCharacter.completedLFunction χ =ᶠ[nhds s]
      fun w => DirichletCharacter.gammaFactor χ w * DirichletCharacter.LFunction χ w := by
    filter_upwards [
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (show s ∈ {w : ℂ | -1 < w.re} from hs1),
      (isOpen_lt Complex.continuous_re continuous_const).mem_nhds
        (show s ∈ {w : ℂ | w.re < 0} from hs0)] with w hw1 hw0
    rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ w
      (Or.inl fun h => by rw [h] at hw0; simp at hw0),
      mul_div_cancel₀ _ (gammaFactor_ne_zero_negativeStrip χ hw1 hw0)]
  have hd : HasDerivAt
      (fun w => DirichletCharacter.gammaFactor χ w * DirichletCharacter.LFunction χ w) _ s :=
    (hasDerivAt_gammaFactor_negativeStrip χ hs1 hs0).mul
      (DirichletCharacter.differentiableAt_LFunction χ s (Or.inr hχ)).hasDerivAt
  rw [hev.deriv_eq, hd.deriv, hev.eq_of_nhds]
  field_simp
  ring

/-- The factorization at the exact W09 shift, with no GRH assumption. -/
theorem logDeriv_LFunction_eq_negative
    {χ : DirichletCharacter ℂ N} (hprim : χ.IsPrimitive) (hχ : χ ≠ 1)
    {a : ℝ} (ha0 : 0 < a) (haHalf : a < 1 / 2) :
    deriv (DirichletCharacter.LFunction χ) (-(a : ℂ))
        / DirichletCharacter.LFunction χ (-(a : ℂ))
      = deriv (DirichletCharacter.completedLFunction χ) (-(a : ℂ))
          / DirichletCharacter.completedLFunction χ (-(a : ℂ))
        - gammaLogDeriv χ (-(a : ℂ)) := by
  apply logDeriv_LFunction_eq_negativeStrip hprim hχ
  · simp only [neg_re, ofReal_re]
    linarith
  · simp only [neg_re, ofReal_re]
    linarith

end FM06.W09.NegativeShift

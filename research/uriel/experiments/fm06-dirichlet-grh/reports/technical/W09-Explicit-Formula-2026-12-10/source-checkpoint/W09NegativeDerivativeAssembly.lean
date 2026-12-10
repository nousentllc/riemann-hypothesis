import W09NegativeZeroDerivative
import W09NegativeGammaDerivative

/-! # Assembly of the negative-point derivative of L'/L

Both infinite families are the exact same-character families required to
unpair the negative-shift residue formula. This candidate adds no premise
beyond the explicit nonvanishing hypothesis and character/shift assumptions.
It remains pending compilation and dependency audit.
-/

namespace FM06.W09.NegativeShift

open Complex Erdos985 Erdos985.Analytic LLS
open scoped Classical

variable {N : ℕ} [NeZero N]

theorem hasDerivAt_logDeriv_LFunction_negative
    (hGRH : DirichletLNonvanishingRightOfHalf)
    {χ : DirichletCharacter ℂ N} (hprim : χ.IsPrimitive) (hχ : χ ≠ 1)
    {a : ℝ} (ha0 : 0 < a) (haHalf : a < 1 / 2) :
    HasDerivAt
      (fun s => deriv (DirichletCharacter.LFunction χ) s
        / DirichletCharacter.LFunction χ s)
      (-(∑' ρ : {ρ : ℂ // DirichletCharacter.completedLFunction χ ρ = 0},
          (analyticOrderNatAt (DirichletCharacter.completedLFunction χ) ρ : ℂ)
            * (1 / (-(a : ℂ) - ρ) ^ 2))
        - ∑' k : ℕ, 1 / (-(a : ℂ) + ((2 * k + parity χ : ℕ) : ℂ)) ^ 2)
      (-(a : ℂ)) := by
  obtain ⟨-, hD⟩ := hasDerivAt_D_negative hGRH hprim hχ ha0 haHalf
  obtain ⟨-, hG⟩ := hasDerivAt_gammaLogDeriv_negative χ a ha0 haHalf
  have hev :
      (fun s => deriv (DirichletCharacter.LFunction χ) s
        / DirichletCharacter.LFunction χ s)
      =ᶠ[nhds (-(a : ℂ))] fun s => D χ s - gammaLogDeriv χ s := by
    filter_upwards [
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (show -(a : ℂ) ∈ {w : ℂ | -1 < w.re} by
          simp only [Set.mem_setOf_eq, neg_re, ofReal_re]
          linarith),
      (isOpen_lt Complex.continuous_re continuous_const).mem_nhds
        (show -(a : ℂ) ∈ {w : ℂ | w.re < 0} by
          simp only [Set.mem_setOf_eq, neg_re, ofReal_re]
          linarith)] with s hs1 hs0
    exact logDeriv_LFunction_eq_negativeStrip hprim hχ hs1 hs0
  exact (hD.sub hG).congr_of_eventuallyEq hev

theorem deriv_logDeriv_LFunction_negative
    (hGRH : DirichletLNonvanishingRightOfHalf)
    {χ : DirichletCharacter ℂ N} (hprim : χ.IsPrimitive) (hχ : χ ≠ 1)
    {a : ℝ} (ha0 : 0 < a) (haHalf : a < 1 / 2) :
    deriv (fun s => deriv (DirichletCharacter.LFunction χ) s
        / DirichletCharacter.LFunction χ s) (-(a : ℂ))
      = -(∑' ρ : {ρ : ℂ // DirichletCharacter.completedLFunction χ ρ = 0},
          (analyticOrderNatAt (DirichletCharacter.completedLFunction χ) ρ : ℂ)
            * (1 / (-(a : ℂ) - ρ) ^ 2))
        - ∑' k : ℕ, 1 / (-(a : ℂ) + ((2 * k + parity χ : ℕ) : ℂ)) ^ 2 :=
  (hasDerivAt_logDeriv_LFunction_negative hGRH hprim hχ ha0 haHalf).deriv

end FM06.W09.NegativeShift

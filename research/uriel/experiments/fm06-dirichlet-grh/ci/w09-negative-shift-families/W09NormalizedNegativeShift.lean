import W09NegativeShiftIdentity

/-!
# The W09 real smoothing weight

Normalize the real-cutoff paired identity by `x^(-a)`, and identify the exact
finite weight with the real power `(n/x)^a`. This remains a paired identity:
reflected derivative estimates and the twelve numerical contradictions are downstream.
-/

namespace FM06.W09.NegativeShift

open Complex ArithmeticFunction MeasureTheory Erdos985 Erdos985.Analytic
open scoped Classical

variable {N : ℕ} [NeZero N]

/-- The paired negative-shift identity with the exact real W09 smoothing weight. -/
theorem normalizedPairedNegativeShiftIdentity
    (hGRH : DirichletLNonvanishingRightOfHalf)
    {χ : DirichletCharacter ℂ N} (hprim : χ.IsPrimitive) (hχ : χ ≠ 1)
    (x : ℝ) (hx : 1 ≤ x) (a : ℝ) (ha0 : 0 < a) (haHalf : a < 1 / 2) :
    ∑ n ∈ Finset.range (Nat.floor x + 1),
        (Λ n : ℂ) * χ n * ((((n : ℝ) / x) ^ a : ℝ) : ℂ) *
          (Real.log (x / n) : ℂ)
      = (x : ℂ) ^ (-(a : ℂ)) *
        (-(∑' ρ, zeroResidueFamily χ x a ρ)
          - (∑' k, gammaResidueFamily x a (parity χ) k)
          - deriv (DirichletCharacter.LFunction χ) (2 - (a : ℂ))
              / DirichletCharacter.LFunction χ (2 - (a : ℂ)) *
                (Real.log x : ℂ)) := by
  obtain ⟨_, _, hid⟩ := pairedNegativeShiftIdentity hGRH hprim hχ x hx a ha0 haHalf
  have hx0 : 0 < x := by linarith
  have hweight (n : ℕ) : ((((n : ℝ) / x) ^ a : ℝ) : ℂ) =
      (x : ℂ) ^ (-(a : ℂ)) * (n : ℂ) ^ (a : ℂ) := by
    rw [Complex.ofReal_cpow (div_nonneg (Nat.cast_nonneg n) hx0.le) a,
      Complex.ofReal_div,
      Complex.div_cpow_ofReal_nonneg (Nat.cast_nonneg n) hx0.le]
    simp only [Complex.ofReal_natCast]
    rw [Complex.cpow_neg, div_eq_mul_inv]
    ring
  calc
    _ = (x : ℂ) ^ (-(a : ℂ)) *
        (∑ n ∈ Finset.range (Nat.floor x + 1),
          (Λ n : ℂ) * χ n * (n : ℂ) ^ (a : ℂ) * (Real.log (x / n) : ℂ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [hweight]
      ring
    _ = _ := congrArg (fun z : ℂ => (x : ℂ) ^ (-(a : ℂ)) * z) hid

end FM06.W09.NegativeShift

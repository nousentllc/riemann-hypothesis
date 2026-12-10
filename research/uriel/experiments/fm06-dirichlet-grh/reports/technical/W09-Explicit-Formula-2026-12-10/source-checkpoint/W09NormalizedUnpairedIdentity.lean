import W09NegativeUnpairedIdentity

/-! # Exact W09 smoothing-weight explicit formula

The finite real weight is `(n / x)^a * log(x / n)`. Multiplication by
`x^(-a)` is absorbed into both powered residue families, while the two
negative-point logarithmic derivative terms retain that scalar. This is
an uncompiled continuation candidate, not a closed middle cell.
-/

namespace FM06.W09.NegativeShift

open Complex ArithmeticFunction Erdos985 Erdos985.Analytic
open scoped Classical

variable {N : ℕ} [NeZero N]

noncomputable def zeroPowerFamily (χ : DirichletCharacter ℂ N) (x a : ℝ)
    (ρ : {ρ : ℂ // DirichletCharacter.completedLFunction χ ρ = 0}) : ℂ :=
  (analyticOrderNatAt (DirichletCharacter.completedLFunction χ) ρ : ℂ)
    * ((x : ℂ) ^ (ρ : ℂ) / ((ρ : ℂ) + (a : ℂ)) ^ 2)

noncomputable def gammaPowerFamily (x a : ℝ) (κ k : ℕ) : ℂ :=
  (x : ℂ) ^ (-((2 * k + κ : ℕ) : ℂ))
    / ((a : ℂ) - ((2 * k + κ : ℕ) : ℂ)) ^ 2

theorem normalizedUnpairedNegativeShiftIdentity
    (hGRH : DirichletLNonvanishingRightOfHalf)
    {χ : DirichletCharacter ℂ N} (hprim : χ.IsPrimitive) (hχ : χ ≠ 1)
    (x : ℝ) (hx : 1 ≤ x) (a : ℝ) (ha0 : 0 < a) (haHalf : a < 1 / 2) :
    Summable (zeroPowerFamily χ x a) ∧
    Summable (gammaPowerFamily x a (parity χ)) ∧
    (∑ n ∈ Finset.range (Nat.floor x + 1),
      (Λ n : ℂ) * χ n * ((((n : ℝ) / x) ^ a : ℝ) : ℂ)
        * (Real.log (x / n) : ℂ))
      = -(∑' ρ, zeroPowerFamily χ x a ρ)
        - (∑' k, gammaPowerFamily x a (parity χ) k)
        - (x : ℂ) ^ (-(a : ℂ)) *
          (deriv (DirichletCharacter.LFunction χ) (-(a : ℂ))
              / DirichletCharacter.LFunction χ (-(a : ℂ)) * (Real.log x : ℂ)
            + deriv (fun s => deriv (DirichletCharacter.LFunction χ) s
                / DirichletCharacter.LFunction χ s) (-(a : ℂ))) := by
  have hx0 : 0 < x := by linarith
  have hxne : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx0.ne'
  let b : ℂ := (x : ℂ) ^ (-(a : ℂ))
  let Zraw : {ρ : ℂ // DirichletCharacter.completedLFunction χ ρ = 0} → ℂ :=
    fun ρ => (analyticOrderNatAt (DirichletCharacter.completedLFunction χ) ρ : ℂ)
      * ((x : ℂ) ^ ((ρ : ℂ) + (a : ℂ)) / ((ρ : ℂ) + (a : ℂ)) ^ 2)
  let Γraw : ℕ → ℂ := fun k =>
    (x : ℂ) ^ (-((2 * k + parity χ : ℕ) : ℂ) + (a : ℂ))
      / (-((2 * k + parity χ : ℕ) : ℂ) + (a : ℂ)) ^ 2
  let Sraw : ℂ := ∑ n ∈ Finset.range (Nat.floor x + 1),
    (Λ n : ℂ) * χ n * (n : ℂ) ^ (a : ℂ) * (Real.log (x / n) : ℂ)
  let c : ℂ := deriv (DirichletCharacter.LFunction χ) (-(a : ℂ))
    / DirichletCharacter.LFunction χ (-(a : ℂ))
  let d : ℂ := deriv (fun s => deriv (DirichletCharacter.LFunction χ) s
    / DirichletCharacter.LFunction χ s) (-(a : ℂ))
  let lx : ℂ := (Real.log x : ℂ)
  have h := unpaired_identity_negative hGRH hprim hχ x hx (-a)
    (by linarith) (by linarith)
  simp only [ofReal_neg, neg_neg, sub_neg_eq_add, neg_add_rev] at h
  have hraw : Sraw + c * lx + d = -(∑' ρ, Zraw ρ) - ∑' k, Γraw k := h.2.2
  have hpow (z : ℂ) : b * (x : ℂ) ^ (z + (a : ℂ)) = (x : ℂ) ^ z := by
    dsimp [b]
    rw [← cpow_add _ _ hxne]
    congr 1
    ring
  have hZ (ρ : {ρ : ℂ // DirichletCharacter.completedLFunction χ ρ = 0}) :
      b * Zraw ρ = zeroPowerFamily χ x a ρ := by
    dsimp [Zraw, zeroPowerFamily]
    calc b * ((analyticOrderNatAt (DirichletCharacter.completedLFunction χ) ρ : ℂ)
          * ((x : ℂ) ^ ((ρ : ℂ) + (a : ℂ)) / ((ρ : ℂ) + (a : ℂ)) ^ 2))
        = (analyticOrderNatAt (DirichletCharacter.completedLFunction χ) ρ : ℂ)
          * ((b * (x : ℂ) ^ ((ρ : ℂ) + (a : ℂ))) / ((ρ : ℂ) + (a : ℂ)) ^ 2) := by ring
      _ = _ := by rw [hpow]
  have hΓ (k : ℕ) : b * Γraw k = gammaPowerFamily x a (parity χ) k := by
    dsimp [Γraw, gammaPowerFamily]
    have hden : (-((2 * k + parity χ : ℕ) : ℂ) + (a : ℂ)) ^ 2
        = ((a : ℂ) - ((2 * k + parity χ : ℕ) : ℂ)) ^ 2 := by ring
    rw [← mul_div_assoc, hpow, hden]
  have hZsum : Summable (zeroPowerFamily χ x a) :=
    (h.1.mul_left b).congr hZ
  have hΓsum : Summable (gammaPowerFamily x a (parity χ)) :=
    (h.2.1.mul_left b).congr hΓ
  have hZtsum : b * (∑' ρ, Zraw ρ) = ∑' ρ, zeroPowerFamily χ x a ρ := by
    rw [← tsum_mul_left]
    exact tsum_congr hZ
  have hΓtsum : b * (∑' k, Γraw k) = ∑' k, gammaPowerFamily x a (parity χ) k := by
    rw [← tsum_mul_left]
    exact tsum_congr hΓ
  have hweight (n : ℕ) : ((((n : ℝ) / x) ^ a : ℝ) : ℂ)
      = b * (n : ℂ) ^ (a : ℂ) := by
    rw [Complex.ofReal_cpow (div_nonneg (Nat.cast_nonneg n) hx0.le) a,
      Complex.ofReal_div,
      Complex.div_cpow_ofReal_nonneg (Nat.cast_nonneg n) hx0.le]
    simp only [Complex.ofReal_natCast]
    dsimp [b]
    rw [Complex.cpow_neg, div_eq_mul_inv]
    ring
  have hfinite : (∑ n ∈ Finset.range (Nat.floor x + 1),
      (Λ n : ℂ) * χ n * ((((n : ℝ) / x) ^ a : ℝ) : ℂ)
        * (Real.log (x / n) : ℂ)) = b * Sraw := by
    dsimp [Sraw]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [hweight]
    ring
  have hscaled : b * Sraw + b * (c * lx + d)
      = -(∑' ρ, zeroPowerFamily χ x a ρ)
        - ∑' k, gammaPowerFamily x a (parity χ) k := by
    calc b * Sraw + b * (c * lx + d) = b * (Sraw + c * lx + d) := by ring
      _ = b * (-(∑' ρ, Zraw ρ) - ∑' k, Γraw k) := congrArg (fun z : ℂ => b * z) hraw
      _ = -(b * (∑' ρ, Zraw ρ)) - b * (∑' k, Γraw k) := by ring
      _ = _ := by rw [hZtsum, hΓtsum]
  refine ⟨hZsum, hΓsum, ?_⟩
  rw [hfinite]
  change b * Sraw = -(∑' ρ, zeroPowerFamily χ x a ρ)
    - (∑' k, gammaPowerFamily x a (parity χ) k) - b * (c * lx + d)
  linear_combination hscaled

end FM06.W09.NegativeShift

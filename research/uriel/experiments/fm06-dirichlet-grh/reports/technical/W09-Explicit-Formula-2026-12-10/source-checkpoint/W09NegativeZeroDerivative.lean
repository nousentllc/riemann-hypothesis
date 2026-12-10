import W09NegativeShiftEstimates
import W09NegativeLogDerivative
import LLS.L1.ShiftAux.Deriv

/-! # Own-character zero-square derivative at the W09 negative point

This direct adaptation uses a negative-side ball of radius `-σ / 2`,
accepted shifted-zero geometry, and unconditional completed-L nonvanishing
on the negative half-plane. It retains the original character's zero index
set, avoiding any need to transport multiplicities through the functional
 equation. This source is uncompiled.
-/

namespace FM06.W09.NegativeShift
open Complex ArithmeticFunction Erdos985 Erdos985.Analytic Erdos985.Analytic.BoundsAux
  LLS LLS.ShiftLogAux
open scoped Classical
variable {N : ℕ} [NeZero N]

/-- Direct Hadamard termwise differentiation for `-1/2 < σ < 0`. -/
theorem hasDerivAt_D_negativeStrip (hGRH : DirichletLNonvanishingRightOfHalf) {χ : DirichletCharacter ℂ N}
    (hprim : χ.IsPrimitive) (hχ : χ ≠ 1) {σ : ℝ} (hσlo : -(1 / 2) < σ) (hσ0 : σ < 0) :
    Summable (fun ρ : {ρ : ℂ // DirichletCharacter.completedLFunction χ ρ = 0} =>
        (analyticOrderNatAt (DirichletCharacter.completedLFunction χ) ρ : ℂ)
          * (1 / ((σ : ℂ) - ρ) ^ 2)) ∧
    HasDerivAt (D χ) (-∑' ρ : {ρ : ℂ // DirichletCharacter.completedLFunction χ ρ = 0},
        (analyticOrderNatAt (DirichletCharacter.completedLFunction χ) ρ : ℂ)
          * (1 / ((σ : ℂ) - ρ) ^ 2)) σ := by
  set Λf := DirichletCharacter.completedLFunction χ with hΛf
  set m : {ρ : ℂ // Λf ρ = 0} → ℂ := fun ρ => (analyticOrderNatAt Λf ρ : ℂ) with hm
  have hΛd : Differentiable ℂ Λf := DirichletCharacter.differentiable_completedLFunction hχ
  obtain ⟨-, b, hb⟩ := hadamard_logDeriv hΛd (completedLFunction_zero_ne_zero χ hχ hprim)
    (completedLFunction_growth χ hχ)
  have hZ2 := ShiftAux.summable_Z2 hGRH hprim hχ
  set ε : ℝ := -σ / 2 with hε
  have hε0 : 0 < ε := by rw [hε]; linarith
  set t : Set ℂ := Metric.ball (σ : ℂ) ε with ht
  have hre : ∀ ρ : {ρ : ℂ // Λf ρ = 0}, (ρ : ℂ).re = 1 / 2 :=
    fun ρ => completedLFunction_zero_re hGRH hprim hχ ρ.2
  -- for `s ∈ t`, `|s − ρ| ≥ |ρ|/2`
  have hlow : ∀ ρ : {ρ : ℂ // Λf ρ = 0}, ∀ s ∈ t, ‖(ρ : ℂ)‖ / 2 ≤ ‖s - ρ‖ := by
    intro ρ s hs
    have h1 : ‖(ρ : ℂ)‖ ≤ ‖(σ : ℂ) - ρ‖ := by
      have hg := zeroGeometry (a := -σ) (by linarith) (by linarith) (hre ρ)
      have he : (σ : ℂ) - ρ = -((ρ : ℂ) + ((-σ : ℝ) : ℂ)) := by
        push_cast
        ring
      rw [he, norm_neg]
      exact hg.2.2.2
    have h2 : -σ + 1 / 2 ≤ ‖(σ : ℂ) - ρ‖ := by
      have h := Complex.abs_re_le_norm ((σ : ℂ) - ρ)
      simp only [sub_re, ofReal_re, hre ρ] at h
      rw [abs_of_neg (by linarith)] at h
      linarith
    have hs' : ‖s - σ‖ < ε := by simpa [ht, dist_eq_norm] using hs
    have : ‖(σ : ℂ) - ρ‖ ≤ ‖s - ρ‖ + ‖s - σ‖ := by
      have := norm_sub_le (s - ρ) (s - σ)
      rw [show s - ρ - (s - σ) = (σ : ℂ) - ρ by ring] at this
      linarith
    have : ε ≤ ‖(σ : ℂ) - ρ‖ / 2 := by rw [hε]; linarith
    linarith
  have hρ0 : ∀ ρ : {ρ : ℂ // Λf ρ = 0}, 0 < ‖(ρ : ℂ)‖ := fun ρ => by
    apply norm_pos_iff.2; intro h; have := hre ρ; rw [h] at this; norm_num at this
  have hsne : ∀ ρ : {ρ : ℂ // Λf ρ = 0}, ∀ s ∈ t, s - ρ ≠ 0 := fun ρ s hs h => by
    have := hlow ρ s hs; rw [h, norm_zero] at this; linarith [hρ0 ρ]
  have hσt : (σ : ℂ) ∈ t := Metric.mem_ball_self hε0
  -- termwise data
  set g : {ρ : ℂ // Λf ρ = 0} → ℂ → ℂ := fun ρ s => m ρ * (1 / (s - ρ) + 1 / ρ) with hg
  set g' : {ρ : ℂ // Λf ρ = 0} → ℂ → ℂ := fun ρ s => -(m ρ * (1 / (s - ρ) ^ 2)) with hg'
  have hgd : ∀ ρ y, y ∈ t → HasDerivAt (g ρ) (g' ρ y) y := by
    intro ρ y hy
    have h1 : HasDerivAt (fun s : ℂ => s - ρ) 1 y := (hasDerivAt_id y).sub_const _
    have h2 := (h1.inv (hsne ρ y hy))
    have h3 := (h2.add_const (1 / (ρ : ℂ))).const_mul (m ρ)
    convert h3 using 1
    · funext s; simp [g, one_div]
    · simp only [g', one_div]; ring
  have hbound : ∀ ρ y, y ∈ t → ‖g' ρ y‖ ≤ 4 * ((analyticOrderNatAt Λf ρ : ℝ) / ‖(ρ : ℂ)‖ ^ 2) := by
    intro ρ y hy
    have hl := hlow ρ y hy
    have hp : 0 < ‖(ρ : ℂ)‖ / 2 := by linarith [hρ0 ρ]
    simp only [g', norm_neg, norm_mul, m, Complex.norm_natCast, norm_div, norm_one, norm_pow]
    have : 1 / ‖y - ρ‖ ^ 2 ≤ 1 / (‖(ρ : ℂ)‖ / 2) ^ 2 :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hp.le hl 2)
    have hm0 : (0 : ℝ) ≤ analyticOrderNatAt Λf ρ := Nat.cast_nonneg _
    calc (analyticOrderNatAt Λf ρ : ℝ) * (1 / ‖y - ρ‖ ^ 2)
        ≤ (analyticOrderNatAt Λf ρ : ℝ) * (1 / (‖(ρ : ℂ)‖ / 2) ^ 2) :=
          mul_le_mul_of_nonneg_left this hm0
      _ = 4 * ((analyticOrderNatAt Λf ρ : ℝ) / ‖(ρ : ℂ)‖ ^ 2) := by
          field_simp; ring
  have hΛne : ∀ z : ℂ, z.re < 0 → Λf z ≠ 0 := fun z hz =>
    completedLFunction_ne_zero_negativeStrip hprim hχ hz
  have hσre : ((σ : ℂ)).re < 0 := by simpa using hσ0
  obtain ⟨hs0, -⟩ := hb σ (hΛne _ hσre)
  have hderiv := hasDerivAt_tsum_of_isPreconnected (hZ2.mul_left 4) Metric.isOpen_ball
    (convex_ball _ _).isPreconnected hgd hbound hσt hs0 hσt
  -- `D = b + Σ g` near `σ`
  have hev : D χ =ᶠ[nhds (σ : ℂ)] fun z => b + ∑' ρ, g ρ z := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hσt] with z hz
    have hz' : ‖z - σ‖ < ε := by simpa [ht, dist_eq_norm] using hz
    have hrebound := Complex.abs_re_le_norm (z - σ)
    simp only [sub_re, ofReal_re] at hrebound
    have hdiff : |z.re - σ| < ε := lt_of_le_of_lt hrebound hz'
    rw [abs_lt, hε] at hdiff
    have hz0 : z.re < 0 := by linarith [hdiff.2]
    obtain ⟨-, he⟩ := hb z (hΛne _ hz0)
    simp only [LLS.D]
    rw [he]
  have hsum' : Summable (fun ρ : {ρ : ℂ // Λf ρ = 0} => m ρ * (1 / ((σ : ℂ) - ρ) ^ 2)) := by
    refine Summable.of_norm_bounded (hZ2.mul_left 4) fun ρ => ?_
    have := hbound ρ σ hσt
    simpa [g'] using this
  refine ⟨hsum', ?_⟩
  have h2 := (hderiv.const_add b).congr_of_eventuallyEq hev
  convert h2 using 1
  simp only [g', tsum_neg, m]
  rfl

/-- The exact W09 own-character zero-square family, not an inverse-character reindexing. -/
theorem hasDerivAt_D_negative (hGRH : DirichletLNonvanishingRightOfHalf)
    {χ : DirichletCharacter ℂ N} (hprim : χ.IsPrimitive) (hχ : χ ≠ 1)
    {a : ℝ} (ha0 : 0 < a) (haHalf : a < 1 / 2) :
    Summable (fun ρ : {ρ : ℂ // DirichletCharacter.completedLFunction χ ρ = 0} =>
      (analyticOrderNatAt (DirichletCharacter.completedLFunction χ) ρ : ℂ)
        * (1 / (-(a : ℂ) - ρ) ^ 2)) ∧
    HasDerivAt (D χ)
      (-∑' ρ : {ρ : ℂ // DirichletCharacter.completedLFunction χ ρ = 0},
        (analyticOrderNatAt (DirichletCharacter.completedLFunction χ) ρ : ℂ)
          * (1 / (-(a : ℂ) - ρ) ^ 2)) (-(a : ℂ)) := by
  simpa only [ofReal_neg] using
    hasDerivAt_D_negativeStrip hGRH hprim hχ (σ := -a) (by linarith) (by linarith)

end FM06.W09.NegativeShift

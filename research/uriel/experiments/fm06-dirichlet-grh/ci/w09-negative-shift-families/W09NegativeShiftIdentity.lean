import W09RealPerron
import W09NegativeShiftFamilies

/-!
# Real-cutoff paired explicit formula at negative shift

The proof reuses the accepted Hadamard/gamma decomposition on the safe contour
`Re(s) = 2-a > 1`, the real-cutoff Perron theorem, and the negative-shift family
summability and integral-interchange results. It retains the exact external GRH
proposition and primitive nonprincipal character assumptions.

This is the paired identity. Reflected derivative bounds, exceptional-prime estimates,
numerical middle-cell contradictions, and independent replay remain separate obligations.
-/

namespace FM06.W09.NegativeShift

open Complex ArithmeticFunction MeasureTheory Erdos985 Erdos985.Analytic
  Erdos985.Analytic.PerronAux Erdos985.Analytic.IdentityAux Erdos985.Analytic.BoundsAux
  LLS.LogAux LLS.ShiftLogAux
open scoped Classical

variable {N : ℕ} [NeZero N]

/-- Internal shift-coordinate form with `-1/2 < τ < 0`. -/
theorem shifted_identity_negative (hGRH : DirichletLNonvanishingRightOfHalf) {χ : DirichletCharacter ℂ N}
    (hprim : χ.IsPrimitive) (hχ : χ ≠ 1) (x : ℝ) (hx : 1 ≤ x) (τ : ℝ) (hτ : -(1 / 2) < τ) (hτneg : τ < 0) :
    Summable (fun ρ : {ρ : ℂ // DirichletCharacter.completedLFunction χ ρ = 0} =>
        (analyticOrderNatAt (DirichletCharacter.completedLFunction χ) ρ : ℂ)
          * Rw x ((ρ : ℂ) - τ)) ∧
    Summable (fun k : ℕ => Rw x (-((τ : ℂ) + ((2 * k + parity χ : ℕ) : ℂ)))) ∧
    ∑ n ∈ Finset.range (Nat.floor x + 1),
        (Λ n : ℂ) * χ n * (n : ℂ) ^ (-(τ : ℂ)) * (Real.log ((x : ℝ) / n) : ℂ)
      = -(∑' ρ : {ρ : ℂ // DirichletCharacter.completedLFunction χ ρ = 0},
            (analyticOrderNatAt (DirichletCharacter.completedLFunction χ) ρ : ℂ)
              * Rw x ((ρ : ℂ) - τ))
        - (∑' k : ℕ, Rw x (-((τ : ℂ) + ((2 * k + parity χ : ℕ) : ℂ))))
        - deriv (DirichletCharacter.LFunction χ) (2 + τ)
            / DirichletCharacter.LFunction χ (2 + τ) * (Real.log x : ℂ) := by
  set Λf := DirichletCharacter.completedLFunction χ with hΛf
  set L := DirichletCharacter.LFunction χ with hL
  set G := gammaLogDeriv χ with hG
  set Dz : ℂ → ℂ := fun z => deriv Λf z / Λf z with hD
  set m : {ρ : ℂ // Λf ρ = 0} → ℂ := fun ρ => (analyticOrderNatAt Λf ρ : ℂ) with hm
  set u : ℂ := 2 + τ with hu
  set cu : ℂ := deriv L u / L u with hcu
  set lx : ℂ := (Real.log x : ℂ) with hlx
  set mk : ℕ → ℂ := fun k => ((2 * k + parity χ : ℕ) : ℂ) with hmk
  set w : {ρ : ℂ // Λf ρ = 0} → ℂ := fun ρ => (ρ : ℂ) - τ with hw
  set wk : ℕ → ℂ := fun k => -((τ : ℂ) + mk k) with hwk
  have := countable_zeros hprim hχ
  have hx0 : (0 : ℝ) < x := by linarith
  have hx1 : (1 : ℝ) ≤ x := hx
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (ofReal_ne_zero.2 Real.pi_pos.ne')
  have hs_cont : Continuous fun t : ℝ => (2 : ℂ) + t * I := continuous_line
  have hz_cont : Continuous fun t : ℝ => (2 : ℂ) + t * I + τ := hs_cont.add continuous_const
  have hzre : ∀ t : ℝ, ((2 : ℂ) + t * I + τ).re = 2 + τ := fun t => by simp
  have hure : u.re = 2 + τ := by simp [hu]
  have hΛd : Differentiable ℂ Λf := DirichletCharacter.differentiable_completedLFunction hχ
  have hLd : Differentiable ℂ L := DirichletCharacter.differentiable_LFunction hχ
  have hΛne : ∀ z : ℂ, 1 ≤ z.re → Λf z ≠ 0 := fun z hz =>
    DirichletCharacter.completedLFunction_ne_zero_of_one_le_re χ (Or.inl hχ) hz
  have hLne : ∀ z : ℂ, 1 ≤ z.re → L z ≠ 0 := fun z hz =>
    DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) hz
  obtain ⟨hsum_ε, b, hb⟩ := hadamard_logDeriv hΛd (completedLFunction_zero_ne_zero χ hχ hprim)
    (completedLFunction_growth χ hχ)
  have hre : ∀ ρ : {ρ : ℂ // Λf ρ = 0}, (ρ : ℂ).re = 1 / 2 :=
    fun ρ => completedLFunction_zero_re hGRH hprim hχ ρ.2
  have hwre : ∀ ρ, (w ρ).re = 1 / 2 - τ := fun ρ => by simp [w, hre ρ]
  have hw0 : ∀ ρ, w ρ ≠ 0 := fun ρ h => by
    have := hwre ρ; rw [h] at this; simp at this; linarith
  have hκ : parity χ = 0 ∨ parity χ = 1 :=
    Nat.le_one_iff_eq_zero_or_eq_one.mp (parity_le_one χ)
  have hneg0 : 0 < -τ := by linarith
  have hnegHalf : -τ < 1 / 2 := by linarith
  have hZF := zeroFamily hGRH hprim hχ x hx (-τ) hneg0 hnegHalf
  have hGF := gammaFamily x hx (-τ) hneg0 hnegHalf (parity χ) hκ
  /- the zero family -/
  let F : {ρ : ℂ // Λf ρ = 0} → ℝ → ℂ := fun ρ t => m ρ * lpair x (w ρ) t
  have hF_eq : F = zeroPairFamily χ x (-τ) := by
    funext ρ t
    simp only [F, m, w, zeroPairFamily, hΛf, ofReal_neg, sub_eq_add_neg]
  have hF_int : ∀ ρ, Integrable (F ρ) := by
    rw [hF_eq]
    exact hZF.1
  have hF_sum : Summable fun ρ => ∫ t, ‖F ρ t‖ := by
    simpa only [F, m, w, zeroPairFamily, ofReal_neg, sub_eq_add_neg] using hZF.2.1
  have hF_hasSum : ∀ t : ℝ, HasSum (fun ρ => F ρ t)
      ((Dz ((2 : ℂ) + t * I + τ) - Dz u) * lkern x t) := by
    intro t
    obtain ⟨h1s, h1e⟩ := hb ((2 : ℂ) + t * I + τ) (hΛne _ (by rw [hzre]; linarith))
    obtain ⟨h2s, h2e⟩ := hb u (hΛne _ (by rw [hure]; linarith))
    have := (h1s.hasSum.sub h2s.hasSum).mul_right (lkern x t)
    convert this using 1
    · funext ρ
      simp only [F, m, lpair, w, hu]
      have e1 : (2 : ℂ) + t * I - ((ρ : ℂ) - τ) = (2 : ℂ) + t * I + τ - ρ := by ring
      have e2 : (2 : ℂ) - ((ρ : ℂ) - τ) = 2 + τ - ρ := by ring
      rw [e1, e2]
      ring
    · simp only [hD]
      rw [h1e, h2e]
      ring
  have hD_cont : Continuous fun t : ℝ => Dz ((2 : ℂ) + t * I + τ) := by
    have hcd : Continuous (deriv Λf) := (hΛd.contDiff (n := 1)).continuous_deriv le_rfl
    exact (hcd.comp hz_cont).div (hΛd.continuous.comp hz_cont)
      (fun t => hΛne _ (by rw [hzre]; linarith))
  have hF1_int : Integrable fun t : ℝ => (Dz ((2 : ℂ) + t * I + τ) - Dz u) * lkern x t :=
    integrable_of_hasSum
      ((hD_cont.sub continuous_const).aestronglyMeasurable.mul (integrable_lkern hx0).1)
      hF_int hF_sum hF_hasSum
  have hF1_integral : (1 / (2 * Real.pi) : ℂ) *
      ∫ t : ℝ, (Dz ((2 : ℂ) + t * I + τ) - Dz u) * lkern x t = ∑' ρ, m ρ * Rw x (w ρ) := by
    rw [show (fun t : ℝ => (Dz ((2 : ℂ) + t * I + τ) - Dz u) * lkern x t)
        = fun t => ∑' ρ, F ρ t from funext fun t => (hF_hasSum t).tsum_eq.symm,
      ← integral_tsum_of_summable_integral_norm hF_int hF_sum, ← tsum_mul_left]
    refine tsum_congr fun ρ => ?_
    simp only [F]
    rw [integral_const_mul, mul_left_comm,
      integral_lpair hx1 (by rw [hwre]; linarith) (hw0 ρ)]
    rfl
  /- the gamma family -/
  let Gk : ℕ → ℝ → ℂ := fun k t => lpair x (wk k) t
  have hGk_eq : Gk = gammaPairFamily x (-τ) (parity χ) := by
    funext k t
    simp only [Gk, wk, mk, gammaPairFamily, ofReal_neg, sub_eq_add_neg,
      neg_add_rev, add_comm]
  have hGk_int : ∀ k, Integrable (Gk k) := by
    rw [hGk_eq]
    exact hGF.1
  have hGk_sum : Summable fun k => ∫ t, ‖Gk k t‖ := by
    simpa only [Gk, wk, mk, gammaPairFamily, ofReal_neg, sub_eq_add_neg,
      neg_add_rev, add_comm] using hGF.2.1
  have hGk_hasSum : ∀ t : ℝ, HasSum (fun k => Gk k t)
      (-(G ((2 : ℂ) + t * I + τ) - G u) * lkern x t) := by
    intro t
    have h1 := hasSum_gammaLogDeriv χ (s := (2 : ℂ) + t * I + τ) (by rw [hzre]; linarith)
    have h2 := hasSum_gammaLogDeriv χ (s := u) (by rw [hure]; linarith)
    have := ((h2.sub h1).mul_right (lkern x t))
    convert this using 1
    · funext k
      simp only [Gk, lpair, wk, mk]
      ring
    · simp only [hG]; ring
  /- Perron -/
  set a : ℕ → ℂ := fun n => (χ n : ℂ) * (Λ n : ℂ) * (n : ℂ) ^ (-(τ : ℂ)) with ha
  set a0 : ℕ → ℂ := fun n => (χ n : ℂ) * (Λ n : ℂ) with ha0
  have hterm : ∀ (z : ℂ) (n : ℕ), LSeries.term a z n = LSeries.term a0 (z + τ) n := by
    intro z n
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn]
      have hnc : (n : ℂ) ≠ 0 := by exact_mod_cast hn
      simp only [a, a0]
      rw [cpow_add _ _ hnc, cpow_neg]
      field_simp
  have hLa : ∀ z : ℂ, LSeries a z = LSeries a0 (z + τ) := fun z => by
    unfold LSeries; exact tsum_congr (hterm z)
  have ha_sum : Summable fun n : ℕ => ‖a n‖ / (n : ℝ) ^ (2 : ℝ) := by
    have hs := (DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ (s := 2 + τ)
      (by simp; linarith)).norm
    refine hs.congr fun n => ?_
    have e := hterm 2 n
    rw [show (2 : ℂ) + τ = 2 + (τ : ℂ) from rfl] at e
    change ‖LSeries.term a0 (2 + τ) n‖ = _
    rw [← e, LSeries.norm_term_eq]
    rcases eq_or_ne n 0 with rfl | hn
    · simp [a]
    · simp only [hn, ↓reduceIte]
      norm_num
  have hP := FM06.W09.RealPerron.perron_log_weighted_real a ha_sum x hx0
  have hLS : ∀ z : ℂ, 1 < z.re → LSeries a0 z = -(Dz z - G z) := fun z hz => by
    have h1 := DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hz
    have h2 := logDeriv_LFunction_eq hχ hz
    rw [← DirichletCharacter.LFunction_eq_LSeries χ hz,
      ← DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hz] at h1
    change LSeries a0 z = _ at h1
    rw [h1, neg_div, h2]
  have hcu' : cu = Dz u - G u := logDeriv_LFunction_eq hχ (by rw [hure]; linarith)
  set H : ℝ → ℂ := fun t => LSeries a ((2 : ℂ) + t * I) * lkern x t with hH
  have hH_eq : ∀ t, H t = -(Dz ((2 : ℂ) + t * I + τ) - G ((2 : ℂ) + t * I + τ)) * lkern x t :=
    fun t => by simp only [hH]; rw [hLa, hLS _ (by rw [hzre]; linarith)]
  have hH_int : Integrable H := by
    have hcont : Continuous fun t : ℝ => LSeries a ((2 : ℂ) + t * I) := by
      have hcd : Continuous (deriv L) := (hLd.contDiff (n := 1)).continuous_deriv le_rfl
      have : (fun t : ℝ => LSeries a ((2 : ℂ) + t * I))
          = fun t : ℝ => -(deriv L ((2 : ℂ) + t * I + τ) / L ((2 : ℂ) + t * I + τ)) := by
        funext t
        have hz : 1 < ((2 : ℂ) + t * I + τ).re := by rw [hzre]; linarith
        rw [hLa, hLS _ hz, ← logDeriv_LFunction_eq hχ hz]
      rw [this]
      exact ((hcd.comp hz_cont).div (hLd.continuous.comp hz_cont)
        (fun t => hLne _ (by rw [hzre]; linarith))).neg
    set B := ∑' n, ‖LSeries.term a 2 n‖
    have hs2 : Summable fun n => ‖LSeries.term a 2 n‖ := by
      refine ha_sum.congr fun n => ?_
      rw [LSeries.norm_term_eq]
      rcases eq_or_ne n 0 with rfl | hn
      · simp [a]
      · simp [hn]
    have hbd : ∀ t : ℝ, ‖LSeries a ((2 : ℂ) + t * I)‖ ≤ B := fun t => by
      have heq : (fun n => ‖LSeries.term a ((2 : ℂ) + t * I) n‖)
          = fun n => ‖LSeries.term a 2 n‖ := by
        funext n; rw [LSeries.norm_term_eq, LSeries.norm_term_eq]; simp
      calc ‖LSeries a ((2 : ℂ) + t * I)‖ ≤ ∑' n, ‖LSeries.term a ((2 : ℂ) + t * I) n‖ :=
            norm_tsum_le_tsum_norm (by rw [heq]; exact hs2)
        _ = B := by rw [heq]
    refine Integrable.mono' ((integrable_lkern hx0).norm.const_mul B)
      (hcont.aestronglyMeasurable.mul (integrable_lkern hx0).1)
      (Filter.Eventually.of_forall fun t => ?_)
    simp only [hH]
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hbd t) (norm_nonneg _)
  /- the gamma family is integrable, as a combination of the others -/
  have hGsum_fun : (fun t : ℝ => ∑' k, Gk k t)
      = fun t => -H t - (Dz ((2 : ℂ) + t * I + τ) - Dz u) * lkern x t - cu * lkern x t := by
    funext t
    rw [(hGk_hasSum t).tsum_eq, hH_eq, hcu']
    ring
  have hGsum_int : Integrable fun t : ℝ => ∑' k, Gk k t := by
    rw [hGsum_fun]
    exact (hH_int.neg.sub hF1_int).sub ((integrable_lkern hx0).const_mul _)
  have hG_integral : (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ, ∑' k, Gk k t = ∑' k, Rw x (wk k) := by
    simpa only [Gk, wk, mk, gammaPairFamily, gammaResidueFamily, ofReal_neg,
      sub_eq_add_neg, neg_add_rev, add_comm] using hGF.2.2.2
  have hK : (1 / (2 * Real.pi) : ℂ) * ∫ t, lkern x t = lx := by
    rw [integral_lkern hx1, ← mul_assoc, one_div_mul_cancel hpi, one_mul]
  /- assemble -/
  have hHsplit : H = fun t : ℝ => -((Dz ((2 : ℂ) + t * I + τ) - Dz u) * lkern x t)
      - (∑' k, Gk k t) - cu * lkern x t := by
    funext t
    have h := congrFun hGsum_fun t
    rw [h]; ring
  have hint : ∫ t, H t = -(∫ t : ℝ, (Dz ((2 : ℂ) + t * I + τ) - Dz u) * lkern x t)
      - (∫ t : ℝ, ∑' k, Gk k t) - cu * ∫ t, lkern x t := by
    have i1 := integral_sub (hF1_int.neg.sub hGsum_int) ((integrable_lkern hx0).const_mul cu)
    have i2 := integral_sub hF1_int.neg hGsum_int
    simp only [Pi.neg_apply, Pi.sub_apply] at i1 i2
    rw [hHsplit]
    simp only
    rw [i1, i2, integral_neg, integral_const_mul]
  have hS_eq : (fun ρ => m ρ * Rw x (w ρ)) = zeroResidueFamily χ x (-τ) := by
    funext ρ
    simp only [m, w, zeroResidueFamily, hΛf, ofReal_neg, sub_eq_add_neg]
  have hSsum : Summable (fun ρ => m ρ * Rw x (w ρ)) := by
    rw [hS_eq]
    exact hZF.2.2.1
  have hGs_eq : (fun k => Rw x (wk k)) = gammaResidueFamily x (-τ) (parity χ) := by
    funext k
    simp only [wk, mk, gammaResidueFamily, ofReal_neg, sub_eq_add_neg,
      neg_add_rev, add_comm]
  have hGsumm : Summable (fun k => Rw x (wk k)) := by
    rw [hGs_eq]
    exact hGF.2.2.1
  refine ⟨hSsum, hGsumm, ?_⟩
  have hlhs : ∑ n ∈ Finset.range (Nat.floor x + 1),
        (Λ n : ℂ) * χ n * (n : ℂ) ^ (-(τ : ℂ)) * (Real.log ((x : ℝ) / n) : ℂ)
      = ∑ n ∈ Finset.range (Nat.floor x + 1), a n * (Real.log ((x : ℝ) / n) : ℂ) :=
    Finset.sum_congr rfl fun n _ => by simp only [a]; ring
  rw [hlhs, hP]
  change (1 / (2 * Real.pi) : ℂ) * ∫ t, H t = _
  rw [hint]
  have e : (1 / (2 * Real.pi) : ℂ) * (-(∫ t : ℝ, (Dz ((2 : ℂ) + t * I + τ) - Dz u) * lkern x t)
      - (∫ t : ℝ, ∑' k, Gk k t) - cu * ∫ t, lkern x t)
      = -((1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ, (Dz ((2 : ℂ) + t * I + τ) - Dz u) * lkern x t)
        - (1 / (2 * Real.pi) : ℂ) * (∫ t : ℝ, ∑' k, Gk k t)
        - cu * ((1 / (2 * Real.pi) : ℂ) * ∫ t, lkern x t) := by ring
  rw [e, hF1_integral, hG_integral, hK]

/-- The paired W09 identity for every real cutoff `x ≥ 1`, with `0 < a < 1/2`.
Both infinite residue families are explicitly summable. -/
theorem pairedNegativeShiftIdentity (hGRH : DirichletLNonvanishingRightOfHalf)
    {χ : DirichletCharacter ℂ N} (hprim : χ.IsPrimitive) (hχ : χ ≠ 1)
    (x : ℝ) (hx : 1 ≤ x) (a : ℝ) (ha0 : 0 < a) (haHalf : a < 1 / 2) :
    Summable (zeroResidueFamily χ x a) ∧
    Summable (gammaResidueFamily x a (parity χ)) ∧
    ∑ n ∈ Finset.range (Nat.floor x + 1),
        (Λ n : ℂ) * χ n * (n : ℂ) ^ (a : ℂ) * (Real.log (x / n) : ℂ)
      = -(∑' ρ, zeroResidueFamily χ x a ρ)
        - (∑' k, gammaResidueFamily x a (parity χ) k)
        - deriv (DirichletCharacter.LFunction χ) (2 - (a : ℂ))
            / DirichletCharacter.LFunction χ (2 - (a : ℂ)) * (Real.log x : ℂ) := by
  have h := shifted_identity_negative hGRH hprim hχ x hx (-a)
    (by linarith) (by linarith)
  have hZexpand : zeroResidueFamily χ x a =
      fun ρ : {ρ : ℂ // DirichletCharacter.completedLFunction χ ρ = 0} =>
        (analyticOrderNatAt (DirichletCharacter.completedLFunction χ) ρ : ℂ)
          * Rw x ((ρ : ℂ) + (a : ℂ)) := by
    funext ρ
    rfl
  have hGexpand : gammaResidueFamily x a (parity χ) =
      fun k : ℕ => Rw x ((a : ℂ) - ((2 * k + parity χ : ℕ) : ℂ)) := by
    funext k
    rfl
  rw [hZexpand, hGexpand]
  simpa only [ofReal_neg, neg_neg, sub_eq_add_neg, neg_add_rev, add_comm] using h

end FM06.W09.NegativeShift

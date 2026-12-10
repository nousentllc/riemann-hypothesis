import W09NegativeShiftIdentity
import W09NegativeDerivativeAssembly
import W09NegativeGammaSeries

/-! # Unpairing the negative-shift logarithmic Perron identity

This module separates the paired residues into the powered zero and gamma
families plus the exact negative-point logarithmic derivative terms.
Summability of the powered families follows from the already summable paired
families and the derivative/difference series; no additional domination
hypothesis is inserted. Candidate pending compilation and theorem audit.
-/

namespace FM06.W09.NegativeShift
open Complex ArithmeticFunction Erdos985 Erdos985.Analytic Erdos985.Analytic.BoundsAux
  LLS LLS.ShiftLogAux
open scoped Classical
variable {N : ℕ} [NeZero N]

/-- Exact unpairing in the negative shift coordinate. -/
theorem unpaired_identity_negative (hGRH : DirichletLNonvanishingRightOfHalf)
    {χ : DirichletCharacter ℂ N} (hprim : χ.IsPrimitive) (hχ : χ ≠ 1)
    (x : ℝ) (hx : 1 ≤ x) (σ : ℝ) (hσlo : -(1 / 2) < σ) (hσ0 : σ < 0) :
    Summable (fun ρ : {ρ : ℂ // DirichletCharacter.completedLFunction χ ρ = 0} =>
      (analyticOrderNatAt (DirichletCharacter.completedLFunction χ) ρ : ℂ)
        * ((x : ℂ) ^ ((ρ : ℂ) - σ) / ((ρ : ℂ) - σ) ^ 2)) ∧
    Summable (fun k : ℕ =>
      (x : ℂ) ^ (-((σ : ℂ) + ((2 * k + parity χ : ℕ) : ℂ)))
        / (-((σ : ℂ) + ((2 * k + parity χ : ℕ) : ℂ))) ^ 2) ∧
    (∑ n ∈ Finset.range (Nat.floor x + 1),
      (Λ n : ℂ) * χ n * (n : ℂ) ^ (-(σ : ℂ)) * (Real.log (x / n) : ℂ))
      + deriv (DirichletCharacter.LFunction χ) σ / DirichletCharacter.LFunction χ σ
        * (Real.log x : ℂ)
      + deriv (fun s => deriv (DirichletCharacter.LFunction χ) s
        / DirichletCharacter.LFunction χ s) σ
      = -(∑' ρ : {ρ : ℂ // DirichletCharacter.completedLFunction χ ρ = 0},
          (analyticOrderNatAt (DirichletCharacter.completedLFunction χ) ρ : ℂ)
            * ((x : ℂ) ^ ((ρ : ℂ) - σ) / ((ρ : ℂ) - σ) ^ 2))
        - ∑' k : ℕ, (x : ℂ) ^ (-((σ : ℂ) + ((2 * k + parity χ : ℕ) : ℂ)))
          / (-((σ : ℂ) + ((2 * k + parity χ : ℕ) : ℂ))) ^ 2 := by
  set Λf := DirichletCharacter.completedLFunction χ with hΛf
  set L := DirichletCharacter.LFunction χ with hL
  set G := gammaLogDeriv χ with hG
  set m : {ρ : ℂ // Λf ρ = 0} → ℂ := fun ρ => (analyticOrderNatAt Λf ρ : ℂ) with hm
  set mk : ℕ → ℂ := fun k => ((2 * k + parity χ : ℕ) : ℂ) with hmk
  set u : ℂ := 2 + σ with hu
  set lx : ℂ := (Real.log x : ℂ) with hlx
  have hx0 : 0 < x := by linarith
  obtain ⟨hS1, hS2, hid⟩ := shifted_identity_negative hGRH hprim hχ x hx σ hσlo hσ0
  have hneg0 : 0 < -σ := by linarith
  have hnegHalf : -σ < 1 / 2 := by linarith
  have hderiv := deriv_logDeriv_LFunction_negative hGRH hprim hχ hneg0 hnegHalf
  simp only [ofReal_neg, neg_neg] at hderiv
  obtain ⟨hQ1, -⟩ := hasDerivAt_D_negativeStrip hGRH hprim hχ hσlo hσ0
  have hQ2 := (hasDerivAt_gammaLogDeriv_negative χ (-σ) hneg0 hnegHalf).1
  simp only [ofReal_neg, neg_neg] at hQ2
  have hΛd : Differentiable ℂ Λf := DirichletCharacter.differentiable_completedLFunction hχ
  have hΛne : ∀ z : ℂ, 1 ≤ z.re → Λf z ≠ 0 := fun z hz =>
    DirichletCharacter.completedLFunction_ne_zero_of_one_le_re χ (Or.inl hχ) hz
  obtain ⟨-, b, hb⟩ := hadamard_logDeriv hΛd (completedLFunction_zero_ne_zero χ hχ hprim)
    (completedLFunction_growth χ hχ)
  have hσre : ((σ : ℂ)).re < 0 := by simpa using hσ0
  have hure : 1 < u.re := by simp [hu]; linarith
  obtain ⟨hbσs, hbσe⟩ := hb σ (completedLFunction_ne_zero_negativeStrip hprim hχ hσre)
  obtain ⟨hbus, hbue⟩ := hb u (hΛne _ hure.le)
  have hre : ∀ ρ : {ρ : ℂ // Λf ρ = 0}, (ρ : ℂ).re = 1 / 2 :=
    fun ρ => completedLFunction_zero_re hGRH hprim hχ ρ.2
  have hρ0 : ∀ ρ : {ρ : ℂ // Λf ρ = 0}, (ρ : ℂ) ≠ 0 := fun ρ h => by
    have := hre ρ; rw [h] at this; norm_num at this
  have hsρ : ∀ ρ : {ρ : ℂ // Λf ρ = 0}, (σ : ℂ) - ρ ≠ 0 := fun ρ h => by
    have := congrArg Complex.re h; simp [hre ρ] at this; linarith
  have huρ : ∀ ρ : {ρ : ℂ // Λf ρ = 0}, u - ρ ≠ 0 := fun ρ h => by
    have := congrArg Complex.re h; simp [hu, hre ρ] at this; linarith
  have hmkre : ∀ k : ℕ, (k : ℝ) ≤ (mk k).re := fun k => by
    simp only [mk, natCast_re]; push_cast; linarith [(Nat.cast_nonneg (parity χ) : (0 : ℝ) ≤ _)]
  have hκ : parity χ = 0 ∨ parity χ = 1 :=
    Nat.le_one_iff_eq_zero_or_eq_one.mp (parity_le_one χ)
  have hsk : ∀ k, (σ : ℂ) + mk k ≠ 0 := by
    intro k h
    apply (gammaGeometry hneg0 hnegHalf (parity χ) hκ k).2.1
    change ((-σ : ℝ) : ℂ) - mk k = 0
    have he : ((-σ : ℝ) : ℂ) - mk k = -((σ : ℂ) + mk k) := by
      push_cast
      ring
    rw [he, h, neg_zero]
  have huk : ∀ k, u + mk k ≠ 0 := fun k h => by
    have := congrArg Complex.re h; simp only [hu, add_re, ofReal_re, zero_re, re_ofNat] at this
    linarith [hmkre k, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  /- the pieces of the zero sum -/
  set Zx : {ρ : ℂ // Λf ρ = 0} → ℂ := fun ρ => m ρ * ((x : ℂ) ^ ((ρ : ℂ) - σ) / ((ρ : ℂ) - σ) ^ 2)
    with hZx
  set Q1 : {ρ : ℂ // Λf ρ = 0} → ℂ := fun ρ => m ρ * (1 / ((σ : ℂ) - ρ) ^ 2) with hQ1d
  set P1 : {ρ : ℂ // Λf ρ = 0} → ℂ := fun ρ =>
    m ρ * ((1 / (u - ρ) + 1 / ρ) - (1 / ((σ : ℂ) - ρ) + 1 / ρ)) with hP1d
  have hP1s : Summable P1 := by
    refine (hbus.sub hbσs).congr fun ρ => ?_
    simp only [P1, m]; ring
  have hP1v : ∑' ρ, P1 ρ = D χ u - D χ σ := by
    rw [show (fun ρ => P1 ρ) = fun ρ => m ρ * (1 / (u - ρ) + 1 / ρ)
        - m ρ * (1 / ((σ : ℂ) - ρ) + 1 / ρ) from funext fun ρ => by simp only [P1]; ring,
      hbus.tsum_sub hbσs]
    simp only [LLS.D]
    rw [hbue, hbσe]; ring
  have hR1 : ∀ ρ, m ρ * Rw x ((ρ : ℂ) - σ) = Zx ρ - Q1 ρ - lx * P1 ρ := by
    intro ρ
    simp only [Rw, Zx, Q1, P1, m, hlx]
    have h1 := hsρ ρ
    have h2 := huρ ρ
    have h3 : (ρ : ℂ) - σ ≠ 0 := fun h => h1 (by rw [← neg_sub, h, neg_zero])
    have h4 : (2 : ℂ) - ((ρ : ℂ) - σ) = u - ρ := by simp only [hu]; ring
    rw [h4]
    have h5 : ((ρ : ℂ) - σ) ^ 2 = ((σ : ℂ) - ρ) ^ 2 := by ring
    rw [h5]
    have h6 := hρ0 ρ
    generalize (x : ℂ) ^ ((ρ : ℂ) - σ) = X
    field_simp
    ring
  have hZxs : Summable Zx := by
    refine ((hS1.add hQ1).add (hP1s.mul_left lx)).congr fun ρ => ?_
    change (m ρ * Rw x ((ρ : ℂ) - σ) + Q1 ρ) + lx * P1 ρ = Zx ρ
    rw [hR1]
    ring
  have hsum1 : ∑' ρ, m ρ * Rw x ((ρ : ℂ) - σ) = ∑' ρ, Zx ρ - ∑' ρ, Q1 ρ - lx * ∑' ρ, P1 ρ := by
    rw [tsum_congr hR1, (hZxs.sub hQ1).tsum_sub (hP1s.mul_left lx), hZxs.tsum_sub hQ1,
      tsum_mul_left]
  /- the pieces of the gamma sum -/
  set Γx : ℕ → ℂ := fun k => (x : ℂ) ^ (-((σ : ℂ) + mk k)) / (-((σ : ℂ) + mk k)) ^ 2 with hΓx
  set Q2 : ℕ → ℂ := fun k => 1 / ((σ : ℂ) + mk k) ^ 2 with hQ2d
  set P2 : ℕ → ℂ := fun k => (1 / (2 + mk k) - 1 / ((σ : ℂ) + mk k))
    - (1 / (2 + mk k) - 1 / (u + mk k)) with hP2d
  have hgσ := hasSum_gammaLogDeriv_negative χ (-σ) hneg0 hnegHalf
  simp only [ofReal_neg, neg_neg] at hgσ
  have hgu := hasSum_gammaLogDeriv χ (s := u) hure
  have hP2h : HasSum P2 (G σ - G u) := by
    have := hgσ.sub hgu
    convert this using 1
    simp only [hG]; ring
  have hR2 : ∀ k, Rw x (-((σ : ℂ) + ((2 * k + parity χ : ℕ) : ℂ))) = Γx k - Q2 k - lx * P2 k := by
    intro k
    change Rw x (-((σ : ℂ) + mk k)) = _
    simp only [Rw, Γx, Q2, P2, hlx]
    have h1 := hsk k
    have h2 := huk k
    have h4 : (2 : ℂ) - -((σ : ℂ) + mk k) = u + mk k := by simp only [hu]; ring
    rw [h4]
    have h3 : (2 : ℂ) + mk k ≠ 0 := fun h => by
      have := congrArg Complex.re h; simp only [add_re, zero_re, re_ofNat] at this
      linarith [hmkre k, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    have h5 : (-((σ : ℂ) + mk k)) ^ 2 = ((σ : ℂ) + mk k) ^ 2 := by ring
    rw [h5]
    generalize (x : ℂ) ^ (-((σ : ℂ) + mk k)) = X
    field_simp
    ring
  have hΓxs : Summable Γx := by
    refine ((hS2.add hQ2).add (hP2h.summable.mul_left lx)).congr fun k => ?_
    change (Rw x (-((σ : ℂ) + ((2 * k + parity χ : ℕ) : ℂ)))
      + Q2 k) + lx * P2 k = Γx k
    rw [hR2]
    ring
  have hsum2 : ∑' k, Rw x (-((σ : ℂ) + ((2 * k + parity χ : ℕ) : ℂ)))
      = ∑' k, Γx k - ∑' k, Q2 k - lx * (G σ - G u) := by
    rw [tsum_congr hR2, (hΓxs.sub hQ2).tsum_sub (hP2h.summable.mul_left lx), hΓxs.tsum_sub hQ2,
      tsum_mul_left, hP2h.tsum_eq]
  /- assemble -/
  have hLσ : deriv L σ / L σ = D χ σ - G σ :=
    logDeriv_LFunction_eq_negativeStrip hprim hχ (by simp; linarith) hσre
  have hLu : deriv L u / L u = D χ u - G u := logDeriv_LFunction_eq hχ hure
  have hkey : (∑ n ∈ Finset.range (Nat.floor x + 1),
        (Λ n : ℂ) * χ n * (n : ℂ) ^ (-(σ : ℂ)) * (Real.log ((x : ℝ) / n) : ℂ))
      + deriv L σ / L σ * lx
      + deriv (fun s => deriv L s / L s) σ = -(∑' ρ, Zx ρ) - ∑' k, Γx k := by
    rw [hid, hsum1, hsum2, hP1v, hderiv, hLσ]
    change -(∑' ρ, Zx ρ - ∑' ρ, Q1 ρ - lx * (D χ u - D χ σ))
      - (∑' k, Γx k - ∑' k, Q2 k - lx * (G σ - G u)) - deriv L u / L u * lx
      + (D χ σ - G σ) * lx + (-(∑' ρ, Q1 ρ) - ∑' k, Q2 k) = _
    rw [hLu]; ring
  exact ⟨hZxs, hΓxs, hkey⟩

end FM06.W09.NegativeShift

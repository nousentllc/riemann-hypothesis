import W09NegativeShiftEstimates
import LLS.L1.ShiftAux.Identity

/-! # Summable paired families for the W09 negative shift
The external nonvanishing proposition supplies the completed-L critical line.
The gamma finite head is retained. No final identity or middle cell is asserted.
-/
namespace FM06.W09.NegativeShift
open Complex ArithmeticFunction MeasureTheory Erdos985 Erdos985.Analytic
  Erdos985.Analytic.PerronAux Erdos985.Analytic.IdentityAux Erdos985.Analytic.BoundsAux
  LLS.LogAux LLS.ShiftLogAux
open scoped Classical
variable {N : ℕ} [NeZero N]

noncomputable def zeroPairFamily (χ : DirichletCharacter ℂ N) (x a : ℝ)
    (ρ : {ρ : ℂ // DirichletCharacter.completedLFunction χ ρ = 0}) (t : ℝ) : ℂ :=
  (analyticOrderNatAt (DirichletCharacter.completedLFunction χ) ρ : ℂ) *
    lpair x ((ρ : ℂ) + (a : ℂ)) t
noncomputable def zeroResidueFamily (χ : DirichletCharacter ℂ N) (x a : ℝ)
    (ρ : {ρ : ℂ // DirichletCharacter.completedLFunction χ ρ = 0}) : ℂ :=
  (analyticOrderNatAt (DirichletCharacter.completedLFunction χ) ρ : ℂ) *
    Rw x ((ρ : ℂ) + (a : ℂ))
noncomputable def gammaPairFamily (x a : ℝ) (κ k : ℕ) (t : ℝ) : ℂ :=
  lpair x ((a : ℂ) - ((2 * k + κ : ℕ) : ℂ)) t
noncomputable def gammaResidueFamily (x a : ℝ) (κ k : ℕ) : ℂ :=
  Rw x ((a : ℂ) - ((2 * k + κ : ℕ) : ℂ))

/-- Zero-family integrability, summable integral norms, residue summability,
and the justified integral-tsum interchange. -/
theorem zeroFamily (hGRH : DirichletLNonvanishingRightOfHalf)
    {χ : DirichletCharacter ℂ N} (hprim : χ.IsPrimitive) (hχ : χ ≠ 1)
    (x : ℝ) (hx : 1 ≤ x) (a : ℝ) (ha0 : 0 < a) (haHalf : a < 1 / 2) :
    (∀ ρ, Integrable (zeroPairFamily χ x a ρ)) ∧
    Summable (fun ρ => ∫ t : ℝ, ‖zeroPairFamily χ x a ρ t‖) ∧
    Summable (zeroResidueFamily χ x a) ∧
    (1 / (2 * Real.pi) : ℂ) * (∫ t : ℝ, ∑' ρ, zeroPairFamily χ x a ρ t) =
      ∑' ρ, zeroResidueFamily χ x a ρ := by
  have := countable_zeros hprim hχ
  have hx0 : 0 < x := by linarith
  have hre : ∀ ρ : {ρ : ℂ // DirichletCharacter.completedLFunction χ ρ = 0},
      (ρ : ℂ).re = 1 / 2 :=
    fun ρ => completedLFunction_zero_re hGRH hprim hχ ρ.2
  have hgeom := fun ρ => zeroGeometry ha0 haHalf (hre ρ)
  have hρ0 : ∀ ρ : {ρ : ℂ // DirichletCharacter.completedLFunction χ ρ = 0},
      (ρ : ℂ) ≠ 0 := fun ρ h => by
    have := hre ρ
    rw [h] at this
    norm_num at this
  have hF_int : ∀ ρ, Integrable (zeroPairFamily χ x a ρ) := fun ρ =>
    (integrable_lpair hx0 (lt_trans (hgeom ρ).2.1 (by norm_num))).const_mul _
  obtain ⟨hsum_ε, b, hb⟩ := hadamard_logDeriv
    (DirichletCharacter.differentiable_completedLFunction hχ)
    (completedLFunction_zero_ne_zero χ hχ hprim) (completedLFunction_growth χ hχ)
  obtain ⟨C, hC0, hCzero, hCgamma⟩ := pairDomination
  have hF_sum : Summable (fun ρ => ∫ t : ℝ, ‖zeroPairFamily χ x a ρ t‖) := by
    refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
      (fun ρ => ?_) ((hsum_ε (1 / 2) (by norm_num)).mul_left (C * x ^ (2 : ℝ)))
    simp only [zeroPairFamily, norm_mul, Complex.norm_natCast, integral_const_mul]
    have hpos : 0 < ‖(ρ : ℂ)‖ := norm_pos_iff.2 (hρ0 ρ)
    have h1 := hCzero x hx0 a ha0 haHalf ρ (hre ρ)
    have h2 : C * x ^ (2 : ℝ) / ‖(ρ : ℂ) + (a : ℂ)‖ ^ (1 + 1 / 2 : ℝ) ≤
        C * x ^ (2 : ℝ) / ‖(ρ : ℂ)‖ ^ (1 + 1 / 2 : ℝ) := by
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      exact Real.rpow_le_rpow hpos.le (hgeom ρ).2.2.2 (by norm_num)
    calc (analyticOrderNatAt (DirichletCharacter.completedLFunction χ) ρ : ℝ) *
          ∫ t : ℝ, ‖lpair x ((ρ : ℂ) + (a : ℂ)) t‖
        ≤ (analyticOrderNatAt (DirichletCharacter.completedLFunction χ) ρ : ℝ) *
            (C * x ^ (2 : ℝ) / ‖(ρ : ℂ)‖ ^ (1 + 1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left (h1.trans h2) (Nat.cast_nonneg _)
      _ = _ := by ring
  have hterm : ∀ ρ, (1 / (2 * Real.pi) : ℂ) *
      (∫ t : ℝ, zeroPairFamily χ x a ρ t) = zeroResidueFamily χ x a ρ := by
    intro ρ
    simp only [zeroPairFamily, zeroResidueFamily]
    rw [integral_const_mul, mul_left_comm,
      integral_lpair hx (lt_trans (hgeom ρ).2.1 (by norm_num)) (hgeom ρ).2.2.1]
    rfl
  have hSsum : Summable (zeroResidueFamily χ x a) := by
    have hs : Summable fun ρ => (1 / (2 * Real.pi) : ℂ) *
        ∫ t : ℝ, zeroPairFamily χ x a ρ t := by
      refine Summable.of_norm_bounded (hF_sum.mul_left (1 / (2 * Real.pi))) fun ρ => ?_
      rw [norm_mul]
      have hc : ‖(1 / (2 * Real.pi) : ℂ)‖ = 1 / (2 * Real.pi) := by
        rw [norm_div, norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
        simp
      rw [hc]
      gcongr
      exact norm_integral_le_integral_norm _
    exact hs.congr hterm
  refine ⟨hF_int, hF_sum, hSsum, ?_⟩
  rw [← integral_tsum_of_summable_integral_norm hF_int hF_sum, ← tsum_mul_left]
  exact tsum_congr hterm

/-- Gamma-family integrability, summable integral norms, residue summability,
and justified termwise integration; the finite zero-index head is retained. -/
theorem gammaFamily (x : ℝ) (hx : 1 ≤ x) (a : ℝ) (ha0 : 0 < a)
    (haHalf : a < 1 / 2) (κ : ℕ) (hκ : κ = 0 ∨ κ = 1) :
    (∀ k, Integrable (gammaPairFamily x a κ k)) ∧
    Summable (fun k => ∫ t : ℝ, ‖gammaPairFamily x a κ k t‖) ∧
    Summable (gammaResidueFamily x a κ) ∧
    (1 / (2 * Real.pi) : ℂ) * (∫ t : ℝ, ∑' k, gammaPairFamily x a κ k t) =
      ∑' k, gammaResidueFamily x a κ k := by
  have hx0 : 0 < x := by linarith
  have hgeom := gammaGeometry ha0 haHalf κ hκ
  have hF_int : ∀ k, Integrable (gammaPairFamily x a κ k) := fun k =>
    integrable_lpair hx0 (lt_trans (hgeom k).1 (by norm_num))
  obtain ⟨C, hC0, hCzero, hCgamma⟩ := pairDomination
  have htail : Summable (fun k : ℕ => ∫ t : ℝ, ‖gammaPairFamily x a κ (k + 1) t‖) := by
    refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
      (fun k => ?_) (summable_rpow32.mul_left (C * x ^ (2 : ℝ)))
    have h1 := hCgamma x hx0 a ha0 haHalf κ hκ (k + 1)
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hknorm : (k : ℝ) + 1 ≤
        ‖(a : ℂ) - ((2 * (k + 1) + κ : ℕ) : ℂ)‖ := by
      simpa only [Nat.cast_add, Nat.cast_one] using
        (hgeom (k + 1)).2.2 (Nat.succ_le_succ (Nat.zero_le k))
    have hb1 : 1 / ‖(a : ℂ) - ((2 * (k + 1) + κ : ℕ) : ℂ)‖ ^ (1 + 1 / 2 : ℝ) ≤
        ((k : ℝ) + 1) ^ (-(3 / 2 : ℝ)) := by
      rw [Real.rpow_neg hk.le, ← one_div, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num]
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      exact Real.rpow_le_rpow hk.le hknorm (by norm_num)
    change (∫ t : ℝ, ‖lpair x ((a : ℂ) - ((2 * (k + 1) + κ : ℕ) : ℂ)) t‖) ≤ _
    refine h1.trans ?_
    calc C * x ^ (2 : ℝ) / ‖(a : ℂ) - ((2 * (k + 1) + κ : ℕ) : ℂ)‖ ^ (1 + 1 / 2 : ℝ)
        = C * x ^ (2 : ℝ) *
          (1 / ‖(a : ℂ) - ((2 * (k + 1) + κ : ℕ) : ℂ)‖ ^ (1 + 1 / 2 : ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hb1 (by positivity)
  have hF_sum : Summable (fun k => ∫ t : ℝ, ‖gammaPairFamily x a κ k t‖) :=
    (summable_nat_add_iff (f := fun k : ℕ => ∫ t : ℝ, ‖gammaPairFamily x a κ k t‖) 1).mp htail
  have hterm : ∀ k, (1 / (2 * Real.pi) : ℂ) *
      (∫ t : ℝ, gammaPairFamily x a κ k t) = gammaResidueFamily x a κ k := by
    intro k
    simp only [gammaPairFamily, gammaResidueFamily]
    rw [integral_lpair hx (lt_trans (hgeom k).1 (by norm_num)) (hgeom k).2.1]
    rfl
  have hSsum : Summable (gammaResidueFamily x a κ) := by
    have hs : Summable fun k => (1 / (2 * Real.pi) : ℂ) *
        ∫ t : ℝ, gammaPairFamily x a κ k t := by
      refine Summable.of_norm_bounded (hF_sum.mul_left (1 / (2 * Real.pi))) fun k => ?_
      rw [norm_mul]
      have hc : ‖(1 / (2 * Real.pi) : ℂ)‖ = 1 / (2 * Real.pi) := by
        rw [norm_div, norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
        simp
      rw [hc]
      gcongr
      exact norm_integral_le_integral_norm _
    exact hs.congr hterm
  refine ⟨hF_int, hF_sum, hSsum, ?_⟩
  rw [← integral_tsum_of_summable_integral_norm hF_int hF_sum, ← tsum_mul_left]
  exact tsum_congr hterm

end FM06.W09.NegativeShift

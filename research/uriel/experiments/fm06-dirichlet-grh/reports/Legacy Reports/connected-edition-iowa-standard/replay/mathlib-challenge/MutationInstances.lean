import BoundStatements
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-! Concrete statements about the independent Mathlib specification. -/
set_option maxRecDepth 4096
namespace FM06.Instances

def WithoutProper (c : ℝ) : Prop :=
  ∀ (q : ℕ) [NeZero q], ∀ H : Subgroup (ZMod q)ˣ,
    ∃ a : (ZMod q)ˣ, a ∉ H ∧ ((a : ZMod q).val : ℝ) ≤ c * Real.log q ^ 2

theorem top_counterexample (c : ℝ) : ¬ WithoutProper c := by
  intro h
  obtain ⟨u, outside, _⟩ := h 3 ⊤
  exact outside (Subgroup.mem_top u)

private theorem three_proper : (⊥ : Subgroup (ZMod 3)ˣ) ≠ ⊤ := by
  intro h
  have hm : (-1 : (ZMod 3)ˣ) ∈ (⊥ : Subgroup (ZMod 3)ˣ) := h ▸ Subgroup.mem_top _
  have he := Subgroup.mem_bot.mp hm
  exact (by decide : (-1 : (ZMod 3)ˣ) ≠ 1) he

theorem bach_half_counterexample : ¬ Ankeny.BachSubgroupBound (1/2) := by
  intro h
  obtain ⟨a, outside, bound⟩ := h 3 ⊥ three_proper
  have upper := Real.log_lt_sub_one_of_pos (by norm_num : (0:ℝ)<3) (by norm_num : (3:ℝ)≠1)
  have pos := Real.log_pos (by norm_num : (1:ℝ)<3)
  have cut : (1/2 : ℝ) * Real.log 3 ^ 2 < 2 := by
    nlinarith [mul_pos (show 0 < 2 - Real.log 3 by linarith) (show 0 < 2 + Real.log 3 by linarith)]
  have small : (a : ZMod 3).val < 2 := by exact_mod_cast (lt_of_le_of_lt bound cut)
  have all : ∀ u : (ZMod 3)ˣ, (u : ZMod 3).val < 2 → u = 1 := by decide +kernel
  exact outside (Subgroup.mem_bot.mpr (all a small))

private theorem nine_upper : Real.log 9 < 14/5 := by
  have h := Real.strictMonoOn_log (by norm_num : (9:ℝ)∈Set.Ioi 0) (by norm_num : (2^4:ℝ)∈Set.Ioi 0) (by norm_num : (9:ℝ)<2^4)
  rw [Real.log_pow] at h
  norm_num1 at h
  have L := Real.log_two_lt_d9
  norm_num1 at L
  linarith

theorem miller_quarter_counterexample : ¬ Miller.MillerStatement (1/4) := by
  intro h
  obtain ⟨a, positive, bound, witness⟩ := h 9 (by decide) (by decide) (by decide)
  have pos := Real.log_pos (by norm_num : (1:ℝ)<9)
  have cut : (1/4 : ℝ) * Real.log 9 ^ 2 < 2 := by
    nlinarith [mul_pos (show 0 < 14/5 - Real.log 9 by linarith [nine_upper]) (show 0 < 14/5 + Real.log 9 by linarith)]
  have small : a < 2 := by exact_mod_cast (lt_of_le_of_lt bound cut)
  have one : a=1 := by omega
  subst a
  exact witness (Or.inl (by simp))

private theorem three_below {n : ℕ} (hn : 8 ≤ n) : (3:ℝ) ≤ 2 * Real.log n ^ 2 := by
  have increase : Real.log ((2:ℝ)^3) ≤ Real.log (n:ℝ) := by
    apply Real.log_le_log (by positivity)
    exact_mod_cast hn
  rw [Real.log_pow] at increase
  norm_num1 at increase
  have L := Real.log_two_gt_d9
  norm_num1 at L
  have lower : 2 ≤ Real.log (n:ℝ) := by linarith
  nlinarith [sq_nonneg (Real.log (n:ℝ)-2)]

private theorem valuation2047 : (2047-1 : ℕ).factorization 2 = 1 := by
  change (2 * 1023 : ℕ).factorization 2 = 1
  rw [Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 1023)]
  decide +kernel

private theorem passes2047 : Miller.IsStrongProbablePrime 2047 2 := by
  unfold Miller.IsStrongProbablePrime
  simp only [valuation2047]
  left
  change (2 : ZMod 2047)^1023 = 1
  decide +kernel

private theorem fails2047 : ¬ Miller.IsStrongProbablePrime 2047 3 := by
  unfold Miller.IsStrongProbablePrime
  simp only [valuation2047]
  rintro (h | ⟨r,hr,h⟩)
  · exact (by decide +kernel : (3 : ZMod 2047)^1023 ≠ 1) h
  · change r < 1 at hr
    have : r = 0 := by omega
    subst r
    exact (by decide +kernel : (3 : ZMod 2047)^1023 ≠ -1) h

theorem example2047 : 2047 = 23 * 89 ∧ Odd 2047 ∧ ¬ Nat.Prime 2047 ∧
    Miller.IsStrongProbablePrime 2047 2 ∧
    (0 < (3:ℕ) ∧ (3:ℝ) ≤ 2 * Real.log 2047 ^ 2 ∧ ¬ Miller.IsStrongProbablePrime 2047 3) := by
  exact ⟨rfl, ⟨1023,rfl⟩, Nat.not_prime_of_dvd_of_lt (by decide : 23 ∣ 2047) (by decide) (by decide), passes2047, by decide, three_below (n:=2047) (by decide), fails2047⟩

private theorem valuation_large : (5455590801-1 : ℕ).factorization 2 = 4 := by
  change (2^4 * 340974425 : ℕ).factorization 2 = 4
  rw [Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 340974425)]
  decide +kernel

private theorem powStepEven {a x y : ZMod 5455590801} {k : ℕ}
    (prior : a^k = x) (square : x*x = y) : a^(k*2) = y := by
  rw [pow_mul, prior, pow_two, square]

private theorem powStepOdd {a x y : ZMod 5455590801} {k : ℕ}
    (prior : a^k = x) (step : x*x*a = y) : a^(k*2+1) = y := by
  rw [pow_succ, pow_mul, prior, pow_two, step]

private theorem oddPower2 : (2 : ZMod 5455590801)^340974425 = 5455590800 := by
  have h1 : (2 : ZMod 5455590801)^1 = 2 := pow_one _
  have h2 : (2 : ZMod 5455590801)^2 = 4 := powStepEven (a:=2) (k:=1) (x:=2) (y:=4) h1 (by decide +kernel)
  have h5 : (2 : ZMod 5455590801)^5 = 32 := powStepOdd (a:=2) (k:=2) (x:=4) (y:=32) h2 (by decide +kernel)
  have h10 : (2 : ZMod 5455590801)^10 = 1024 := powStepEven (a:=2) (k:=5) (x:=32) (y:=1024) h5 (by decide +kernel)
  have h20 : (2 : ZMod 5455590801)^20 = 1048576 := powStepEven (a:=2) (k:=10) (x:=1024) (y:=1048576) h10 (by decide +kernel)
  have h40 : (2 : ZMod 5455590801)^40 = 2937876775 := powStepEven (a:=2) (k:=20) (x:=1048576) (y:=2937876775) h20 (by decide +kernel)
  have h81 : (2 : ZMod 5455590801)^81 = 4711218068 := powStepOdd (a:=2) (k:=40) (x:=2937876775) (y:=4711218068) h40 (by decide +kernel)
  have h162 : (2 : ZMod 5455590801)^162 = 3504471847 := powStepEven (a:=2) (k:=81) (x:=4711218068) (y:=3504471847) h81 (by decide +kernel)
  have h325 : (2 : ZMod 5455590801)^325 = 1102681928 := powStepOdd (a:=2) (k:=162) (x:=3504471847) (y:=1102681928) h162 (by decide +kernel)
  have h650 : (2 : ZMod 5455590801)^650 = 5068094335 := powStepEven (a:=2) (k:=325) (x:=1102681928) (y:=5068094335) h325 (by decide +kernel)
  have h1300 : (2 : ZMod 5455590801)^1300 = 228961087 := powStepEven (a:=2) (k:=650) (x:=5068094335) (y:=228961087) h650 (by decide +kernel)
  have h2601 : (2 : ZMod 5455590801)^2601 = 1823795789 := powStepOdd (a:=2) (k:=1300) (x:=228961087) (y:=1823795789) h1300 (by decide +kernel)
  have h5202 : (2 : ZMod 5455590801)^5202 = 4046542336 := powStepEven (a:=2) (k:=2601) (x:=1823795789) (y:=4046542336) h2601 (by decide +kernel)
  have h10405 : (2 : ZMod 5455590801)^10405 = 1203851495 := powStepOdd (a:=2) (k:=5202) (x:=4046542336) (y:=1203851495) h5202 (by decide +kernel)
  have h20811 : (2 : ZMod 5455590801)^20811 = 660769916 := powStepOdd (a:=2) (k:=10405) (x:=1203851495) (y:=660769916) h10405 (by decide +kernel)
  have h41622 : (2 : ZMod 5455590801)^41622 = 3492643966 := powStepEven (a:=2) (k:=20811) (x:=660769916) (y:=3492643966) h20811 (by decide +kernel)
  have h83245 : (2 : ZMod 5455590801)^83245 = 1365131327 := powStepOdd (a:=2) (k:=41622) (x:=3492643966) (y:=1365131327) h41622 (by decide +kernel)
  have h166491 : (2 : ZMod 5455590801)^166491 = 4223891624 := powStepOdd (a:=2) (k:=83245) (x:=1365131327) (y:=4223891624) h83245 (by decide +kernel)
  have h332982 : (2 : ZMod 5455590801)^332982 = 1453196764 := powStepEven (a:=2) (k:=166491) (x:=4223891624) (y:=1453196764) h166491 (by decide +kernel)
  have h665965 : (2 : ZMod 5455590801)^665965 = 5334065321 := powStepOdd (a:=2) (k:=332982) (x:=1453196764) (y:=5334065321) h332982 (by decide +kernel)
  have h1331931 : (2 : ZMod 5455590801)^1331931 = 5013171143 := powStepOdd (a:=2) (k:=665965) (x:=5334065321) (y:=5013171143) h665965 (by decide +kernel)
  have h2663862 : (2 : ZMod 5455590801)^2663862 = 1674457462 := powStepEven (a:=2) (k:=1331931) (x:=5013171143) (y:=1674457462) h1331931 (by decide +kernel)
  have h5327725 : (2 : ZMod 5455590801)^5327725 = 4516691819 := powStepOdd (a:=2) (k:=2663862) (x:=1674457462) (y:=4516691819) h2663862 (by decide +kernel)
  have h10655450 : (2 : ZMod 5455590801)^10655450 = 2621210020 := powStepEven (a:=2) (k:=5327725) (x:=4516691819) (y:=2621210020) h5327725 (by decide +kernel)
  have h21310901 : (2 : ZMod 5455590801)^21310901 = 1302711863 := powStepOdd (a:=2) (k:=10655450) (x:=2621210020) (y:=1302711863) h10655450 (by decide +kernel)
  have h42621803 : (2 : ZMod 5455590801)^42621803 = 1650592496 := powStepOdd (a:=2) (k:=21310901) (x:=1302711863) (y:=1650592496) h21310901 (by decide +kernel)
  have h85243606 : (2 : ZMod 5455590801)^85243606 = 1839247798 := powStepEven (a:=2) (k:=42621803) (x:=1650592496) (y:=1839247798) h42621803 (by decide +kernel)
  have h170487212 : (2 : ZMod 5455590801)^170487212 = 2940058087 := powStepEven (a:=2) (k:=85243606) (x:=1839247798) (y:=2940058087) h85243606 (by decide +kernel)
  have h340974425 : (2 : ZMod 5455590801)^340974425 = 5455590800 := powStepOdd (a:=2) (k:=170487212) (x:=2940058087) (y:=5455590800) h170487212 (by decide +kernel)
  exact h340974425

private theorem oddPower3 : (3 : ZMod 5455590801)^340974425 = 499511025 := by
  have h1 : (3 : ZMod 5455590801)^1 = 3 := pow_one _
  have h2 : (3 : ZMod 5455590801)^2 = 9 := powStepEven (a:=3) (k:=1) (x:=3) (y:=9) h1 (by decide +kernel)
  have h5 : (3 : ZMod 5455590801)^5 = 243 := powStepOdd (a:=3) (k:=2) (x:=9) (y:=243) h2 (by decide +kernel)
  have h10 : (3 : ZMod 5455590801)^10 = 59049 := powStepEven (a:=3) (k:=5) (x:=243) (y:=59049) h5 (by decide +kernel)
  have h20 : (3 : ZMod 5455590801)^20 = 3486784401 := powStepEven (a:=3) (k:=10) (x:=59049) (y:=3486784401) h10 (by decide +kernel)
  have h40 : (3 : ZMod 5455590801)^40 = 1761578148 := powStepEven (a:=3) (k:=20) (x:=3486784401) (y:=1761578148) h20 (by decide +kernel)
  have h81 : (3 : ZMod 5455590801)^81 = 1633971276 := powStepOdd (a:=3) (k:=40) (x:=1761578148) (y:=1633971276) h40 (by decide +kernel)
  have h162 : (3 : ZMod 5455590801)^162 = 3622289241 := powStepEven (a:=3) (k:=81) (x:=1633971276) (y:=3622289241) h81 (by decide +kernel)
  have h325 : (3 : ZMod 5455590801)^325 = 595189965 := powStepOdd (a:=3) (k:=162) (x:=3622289241) (y:=595189965) h162 (by decide +kernel)
  have h650 : (3 : ZMod 5455590801)^650 = 3612386436 := powStepEven (a:=3) (k:=325) (x:=595189965) (y:=3612386436) h325 (by decide +kernel)
  have h1300 : (3 : ZMod 5455590801)^1300 = 1730797077 := powStepEven (a:=3) (k:=650) (x:=3612386436) (y:=1730797077) h650 (by decide +kernel)
  have h2601 : (3 : ZMod 5455590801)^2601 = 4258415700 := powStepOdd (a:=3) (k:=1300) (x:=1730797077) (y:=4258415700) h1300 (by decide +kernel)
  have h5202 : (3 : ZMod 5455590801)^5202 = 1410724041 := powStepEven (a:=3) (k:=2601) (x:=4258415700) (y:=1410724041) h2601 (by decide +kernel)
  have h10405 : (3 : ZMod 5455590801)^10405 = 3471536100 := powStepOdd (a:=3) (k:=5202) (x:=1410724041) (y:=3471536100) h5202 (by decide +kernel)
  have h20811 : (3 : ZMod 5455590801)^20811 = 3538216470 := powStepOdd (a:=3) (k:=10405) (x:=3471536100) (y:=3538216470) h10405 (by decide +kernel)
  have h41622 : (3 : ZMod 5455590801)^41622 = 565004712 := powStepEven (a:=3) (k:=20811) (x:=3538216470) (y:=565004712) h20811 (by decide +kernel)
  have h83245 : (3 : ZMod 5455590801)^83245 = 1365396996 := powStepOdd (a:=3) (k:=41622) (x:=565004712) (y:=1365396996) h41622 (by decide +kernel)
  have h166491 : (3 : ZMod 5455590801)^166491 = 4985675394 := powStepOdd (a:=3) (k:=83245) (x:=1365396996) (y:=4985675394) h83245 (by decide +kernel)
  have h332982 : (3 : ZMod 5455590801)^332982 = 1930290450 := powStepEven (a:=3) (k:=166491) (x:=4985675394) (y:=1930290450) h166491 (by decide +kernel)
  have h665965 : (3 : ZMod 5455590801)^665965 = 4778306898 := powStepOdd (a:=3) (k:=332982) (x:=1930290450) (y:=4778306898) h332982 (by decide +kernel)
  have h1331931 : (3 : ZMod 5455590801)^1331931 = 611986152 := powStepOdd (a:=3) (k:=665965) (x:=4778306898) (y:=611986152) h665965 (by decide +kernel)
  have h2663862 : (3 : ZMod 5455590801)^2663862 = 5246358969 := powStepEven (a:=3) (k:=1331931) (x:=611986152) (y:=5246358969) h1331931 (by decide +kernel)
  have h5327725 : (3 : ZMod 5455590801)^5327725 = 937784208 := powStepOdd (a:=3) (k:=2663862) (x:=5246358969) (y:=937784208) h2663862 (by decide +kernel)
  have h10655450 : (3 : ZMod 5455590801)^10655450 = 2221583634 := powStepEven (a:=3) (k:=5327725) (x:=937784208) (y:=2221583634) h5327725 (by decide +kernel)
  have h21310901 : (3 : ZMod 5455590801)^21310901 = 322077378 := powStepOdd (a:=3) (k:=10655450) (x:=2221583634) (y:=322077378) h10655450 (by decide +kernel)
  have h42621803 : (3 : ZMod 5455590801)^42621803 = 2896859574 := powStepOdd (a:=3) (k:=21310901) (x:=322077378) (y:=2896859574) h21310901 (by decide +kernel)
  have h85243606 : (3 : ZMod 5455590801)^85243606 = 2118736446 := powStepEven (a:=3) (k:=42621803) (x:=2896859574) (y:=2118736446) h42621803 (by decide +kernel)
  have h170487212 : (3 : ZMod 5455590801)^170487212 = 4923783987 := powStepEven (a:=3) (k:=85243606) (x:=2118736446) (y:=4923783987) h85243606 (by decide +kernel)
  have h340974425 : (3 : ZMod 5455590801)^340974425 = 499511025 := powStepOdd (a:=3) (k:=170487212) (x:=4923783987) (y:=499511025) h170487212 (by decide +kernel)
  exact h340974425

private theorem passesLarge : Miller.IsStrongProbablePrime 5455590801 2 := by
  unfold Miller.IsStrongProbablePrime
  simp only [valuation_large]
  right
  refine ⟨0,by decide,?_⟩
  exact oddPower2.trans (by decide +kernel)

private theorem failsLarge : ¬ Miller.IsStrongProbablePrime 5455590801 3 := by
  unfold Miller.IsStrongProbablePrime
  simp only [valuation_large]
  change ¬ ((3 : ZMod 5455590801)^340974425 = 1 ∨
    ∃ r < 4, (3 : ZMod 5455590801)^(2^r*340974425) = -1)
  rintro (h | ⟨r,hr,h⟩)
  · rw [oddPower3] at h
    exact (by decide +kernel : (499511025 : ZMod 5455590801) ≠ 1) h
  · rw [Nat.mul_comm, pow_mul, oddPower3] at h
    interval_cases r <;> revert h <;> decide +kernel

theorem example5455590801 : 5455590801 = 3 * 691 * 1481 * 1777 ∧ Odd 5455590801 ∧
    ¬ Nat.Prime 5455590801 ∧ Nat.gcd 3 5455590801 = 3 ∧
    Miller.IsStrongProbablePrime 5455590801 2 ∧
    (0 < (3:ℕ) ∧ (3:ℝ) ≤ 2 * Real.log 5455590801 ^ 2 ∧ ¬ Miller.IsStrongProbablePrime 5455590801 3) := by
  exact ⟨rfl, ⟨2727795400,rfl⟩, Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 5455590801) (by decide) (by decide), by decide, passesLarge, by decide,
    three_below (n:=5455590801) (by decide), failsLarge⟩

#print axioms top_counterexample
#print axioms bach_half_counterexample
#print axioms miller_quarter_counterexample
#print axioms example2047
#print axioms example5455590801

/-- The unchanged Bach conclusion has a witness for the same modulus and subgroup. -/
theorem bach_three_positive :
    (⊥ : Subgroup (ZMod 3)ˣ) ≠ ⊤ ∧
    ∃ a : (ZMod 3)ˣ, a ∉ (⊥ : Subgroup (ZMod 3)ˣ) ∧
      ((a : ZMod 3).val : ℝ) ≤ 2 * Real.log 3 ^ 2 := by
  refine ⟨three_proper, -1, ?_, ?_⟩
  · exact fun h => (by decide : (-1:(ZMod 3)ˣ) ≠ 1) (Subgroup.mem_bot.mp h)
  · change (2:ℝ) ≤ 2 * Real.log 3 ^ 2
    have lower : 1 < Real.log 3 := (Real.lt_log_iff_exp_lt (by norm_num)).mpr Real.exp_one_lt_three
    nlinarith [sq_nonneg (Real.log 3 - 1)]
#print axioms bach_three_positive


/-- Halving the published coefficient 2 gives coefficient 1. -/
theorem bach_halved_original : ¬ Ankeny.BachSubgroupBound 1 := by
  intro h
  obtain ⟨a, outside, bound⟩ := h 3 ⊥ three_proper
  have mono := Real.strictMonoOn_log (by norm_num : (3:ℝ)∈Set.Ioi 0)
    (by norm_num : ((2:ℝ)^2)∈Set.Ioi 0) (by norm_num : (3:ℝ)<2^2)
  rw [Real.log_pow] at mono
  norm_num1 at mono
  have L := Real.log_two_lt_d9
  norm_num1 at L
  have upper : Real.log 3 < 7/5 := by linarith
  have pos := Real.log_pos (by norm_num : (1:ℝ)<3)
  have cut : (1:ℝ)*Real.log 3^2 < 2 := by
    nlinarith [mul_pos (show 0 < 7/5 - Real.log 3 by linarith) (show 0 < 7/5 + Real.log 3 by linarith)]
  have small : (a : ZMod 3).val < 2 := by exact_mod_cast (lt_of_le_of_lt bound cut)
  have all : ∀ u : (ZMod 3)ˣ, (u : ZMod 3).val < 2 → u = 1 := by decide +kernel
  exact outside (Subgroup.mem_bot.mpr (all a small))
#print axioms bach_halved_original

end FM06.Instances

import Mathlib
import W09Elementary
import W09WeightedInteger

/-! Candidate source for the alternate W09 budget route. Not compiled in this
recovery session. Analytic enclosure soundness is deliberately explicit. -/
namespace FM06.W09.WeightedBudget
open scoped BigOperators

/-- Upper bound from a weighted budget. No cardinality or sorting premise. -/
theorem weightedEnvelope {ι : Type*} (s u : Finset ι)
    (cost upper weight : ι → ℝ) (lambda budget : ℝ)
    (hsub : s ⊆ u) (hlambda : 0 ≤ lambda)
    (hbudget : ∑ i ∈ s, weight i ≤ budget)
    (hupper : ∀ i ∈ u, cost i ≤ upper i) :
    ∑ i ∈ s, cost i ≤ lambda * budget +
      ∑ i ∈ u, max 0 (upper i - lambda * weight i) := by
  have hp (i : ι) (hi : i ∈ s) :
      cost i ≤ lambda * weight i + max 0 (upper i - lambda * weight i) := by
    have h := hupper i (hsub hi)
    have he := le_max_right (0 : ℝ) (upper i - lambda * weight i)
    linarith
  have hext : ∑ i ∈ s, max 0 (upper i - lambda * weight i) ≤
      ∑ i ∈ u, max 0 (upper i - lambda * weight i) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => le_max_left _ _)
  calc
    ∑ i ∈ s, cost i ≤ ∑ i ∈ s,
        (lambda * weight i + max 0 (upper i - lambda * weight i)) :=
      Finset.sum_le_sum hp
    _ = lambda * (∑ i ∈ s, weight i) +
        ∑ i ∈ s, max 0 (upper i - lambda * weight i) := by
      rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ lambda * budget + ∑ i ∈ u, max 0 (upper i - lambda * weight i) :=
      add_le_add (mul_le_mul_of_nonneg_left hbudget hlambda) hext

/-- An integer truncated subtraction becomes a nonnegative real excess. -/
theorem scaledExcess (u v : ℕ) (d : ℝ) (hd : 0 < d) :
    ((u-v : ℕ) : ℝ) / d = max 0 ((u : ℝ) / d - (v : ℝ) / d) := by
  by_cases h : v ≤ u
  · have hR : (v : ℝ) ≤ (u : ℝ) := by exact_mod_cast h
    have hdiv := div_le_div_of_nonneg_right hR hd.le
    rw [Nat.cast_sub h, max_eq_right (sub_nonneg.mpr hdiv), sub_div]
  · have h' : u ≤ v := le_of_not_ge h
    have hR : (u : ℝ) ≤ (v : ℝ) := by exact_mod_cast h'
    have hdiv := div_le_div_of_nonneg_right hR hd.le
    rw [Nat.sub_eq_zero_of_le h', Nat.cast_zero, zero_div,
      max_eq_left (sub_nonpos.mpr hdiv)]

/-- Strict terminal contradiction with supplied real interpretations. -/
theorem noObstruction {ι : Type*} (s u : Finset ι)
    (cost upper weight : ι → ℝ) (lambda budget lower : ℝ)
    (hsub : s ⊆ u) (hlambda : 0 ≤ lambda)
    (hbudget : ∑ i ∈ s, weight i ≤ budget)
    (hupper : ∀ i ∈ u, cost i ≤ upper i)
    (hlower : lower ≤ ∑ i ∈ s, cost i)
    (hstrict : lambda * budget + ∑ i ∈ u, max 0 (upper i-lambda*weight i) < lower) :
    False :=
  (not_lt_of_ge (hlower.trans (weightedEnvelope s u cost upper weight lambda budget
    hsub hlambda hbudget hupper))) hstrict

theorem logWeight2 : (666666:ℝ)/1000000 ≤ Real.log (2:ℝ) := by
  linarith [FM06.W09.log2Precise.1]

theorem logWeight3 : (1066666:ℝ)/1000000 ≤ Real.log (3:ℝ) := by
  have h := FM06.W09.atanhEnclosure ((1:ℝ)/5) (by norm_num) (by norm_num) 12
  rw [show (1+((1:ℝ)/5))/(1-((1:ℝ)/5)) = (3:ℝ)/(2:ℝ)^1 by norm_num] at h
  rw [Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [FM06.W09.atanhSum,FM06.W09.atanhTail,Finset.sum_range_succ] at h
  rcases h with ⟨hl,hu⟩
  linarith [FM06.W09.log2Precise.1]

theorem logWeight5 : (1555555:ℝ)/1000000 ≤ Real.log (5:ℝ) := by
  have h := FM06.W09.atanhEnclosure ((1:ℝ)/9) (by norm_num) (by norm_num) 12
  rw [show (1+((1:ℝ)/9))/(1-((1:ℝ)/9)) = (5:ℝ)/(2:ℝ)^2 by norm_num] at h
  rw [Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [FM06.W09.atanhSum,FM06.W09.atanhTail,Finset.sum_range_succ] at h
  rcases h with ⟨hl,hu⟩
  linarith [FM06.W09.log2Precise.1]

theorem logWeight7 : (1878787:ℝ)/1000000 ≤ Real.log (7:ℝ) := by
  have h := FM06.W09.atanhEnclosure ((3:ℝ)/11) (by norm_num) (by norm_num) 12
  rw [show (1+((3:ℝ)/11))/(1-((3:ℝ)/11)) = (7:ℝ)/(2:ℝ)^2 by norm_num] at h
  rw [Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [FM06.W09.atanhSum,FM06.W09.atanhTail,Finset.sum_range_succ] at h
  rcases h with ⟨hl,hu⟩
  linarith [FM06.W09.log2Precise.1]

theorem logWeight11 : (2315789:ℝ)/1000000 ≤ Real.log (11:ℝ) := by
  have h := FM06.W09.atanhEnclosure ((3:ℝ)/19) (by norm_num) (by norm_num) 12
  rw [show (1+((3:ℝ)/19))/(1-((3:ℝ)/19)) = (11:ℝ)/(2:ℝ)^3 by norm_num] at h
  rw [Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [FM06.W09.atanhSum,FM06.W09.atanhTail,Finset.sum_range_succ] at h
  rcases h with ⟨hl,hu⟩
  linarith [FM06.W09.log2Precise.1]

theorem logWeight13 : (2476190:ℝ)/1000000 ≤ Real.log (13:ℝ) := by
  have h := FM06.W09.atanhEnclosure ((5:ℝ)/21) (by norm_num) (by norm_num) 12
  rw [show (1+((5:ℝ)/21))/(1-((5:ℝ)/21)) = (13:ℝ)/(2:ℝ)^3 by norm_num] at h
  rw [Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [FM06.W09.atanhSum,FM06.W09.atanhTail,Finset.sum_range_succ] at h
  rcases h with ⟨hl,hu⟩
  linarith [FM06.W09.log2Precise.1]

theorem logWeight17 : (2727272:ℝ)/1000000 ≤ Real.log (17:ℝ) := by
  have h := FM06.W09.atanhEnclosure ((1:ℝ)/33) (by norm_num) (by norm_num) 12
  rw [show (1+((1:ℝ)/33))/(1-((1:ℝ)/33)) = (17:ℝ)/(2:ℝ)^4 by norm_num] at h
  rw [Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [FM06.W09.atanhSum,FM06.W09.atanhTail,Finset.sum_range_succ] at h
  rcases h with ⟨hl,hu⟩
  linarith [FM06.W09.log2Precise.1]

theorem logWeight19 : (2838095:ℝ)/1000000 ≤ Real.log (19:ℝ) := by
  have h := FM06.W09.atanhEnclosure ((3:ℝ)/35) (by norm_num) (by norm_num) 12
  rw [show (1+((3:ℝ)/35))/(1-((3:ℝ)/35)) = (19:ℝ)/(2:ℝ)^4 by norm_num] at h
  rw [Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [FM06.W09.atanhSum,FM06.W09.atanhTail,Finset.sum_range_succ] at h
  rcases h with ⟨hl,hu⟩
  linarith [FM06.W09.log2Precise.1]

theorem logWeight23 : (3025641:ℝ)/1000000 ≤ Real.log (23:ℝ) := by
  have h := FM06.W09.atanhEnclosure ((7:ℝ)/39) (by norm_num) (by norm_num) 12
  rw [show (1+((7:ℝ)/39))/(1-((7:ℝ)/39)) = (23:ℝ)/(2:ℝ)^4 by norm_num] at h
  rw [Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [FM06.W09.atanhSum,FM06.W09.atanhTail,Finset.sum_range_succ] at h
  rcases h with ⟨hl,hu⟩
  linarith [FM06.W09.log2Precise.1]

theorem logWeight29 : (3244444:ℝ)/1000000 ≤ Real.log (29:ℝ) := by
  have h := FM06.W09.atanhEnclosure ((13:ℝ)/45) (by norm_num) (by norm_num) 12
  rw [show (1+((13:ℝ)/45))/(1-((13:ℝ)/45)) = (29:ℝ)/(2:ℝ)^4 by norm_num] at h
  rw [Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [FM06.W09.atanhSum,FM06.W09.atanhTail,Finset.sum_range_succ] at h
  rcases h with ⟨hl,hu⟩
  linarith [FM06.W09.log2Precise.1]

theorem logWeight31 : (3304964:ℝ)/1000000 ≤ Real.log (31:ℝ) := by
  have h := FM06.W09.atanhEnclosure ((15:ℝ)/47) (by norm_num) (by norm_num) 12
  rw [show (1+((15:ℝ)/47))/(1-((15:ℝ)/47)) = (31:ℝ)/(2:ℝ)^4 by norm_num] at h
  rw [Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [FM06.W09.atanhSum,FM06.W09.atanhTail,Finset.sum_range_succ] at h
  rcases h with ⟨hl,hu⟩
  linarith [FM06.W09.log2Precise.1]

theorem weightNum_lower (p : ℕ) (hp : 2 ≤ p) :
    (FM06.W09.WeightedInteger.weightNum p : ℝ)/1000000 ≤ Real.log (p:ℝ) := by
  unfold FM06.W09.WeightedInteger.weightNum
  split_ifs with h31 h29 h23 h19 h17 h13 h11 h7 h5 h3 h2
  · exact logWeight31.trans (Real.log_le_log (by norm_num) (by exact_mod_cast h31))
  · exact logWeight29.trans (Real.log_le_log (by norm_num) (by exact_mod_cast h29))
  · exact logWeight23.trans (Real.log_le_log (by norm_num) (by exact_mod_cast h23))
  · exact logWeight19.trans (Real.log_le_log (by norm_num) (by exact_mod_cast h19))
  · exact logWeight17.trans (Real.log_le_log (by norm_num) (by exact_mod_cast h17))
  · exact logWeight13.trans (Real.log_le_log (by norm_num) (by exact_mod_cast h13))
  · exact logWeight11.trans (Real.log_le_log (by norm_num) (by exact_mod_cast h11))
  · exact logWeight7.trans (Real.log_le_log (by norm_num) (by exact_mod_cast h7))
  · exact logWeight5.trans (Real.log_le_log (by norm_num) (by exact_mod_cast h5))
  · exact logWeight3.trans (Real.log_le_log (by norm_num) (by exact_mod_cast h3))
  · exact logWeight2.trans (Real.log_le_log (by norm_num) (by exact_mod_cast h2))
  · omega

end FM06.W09.WeightedBudget

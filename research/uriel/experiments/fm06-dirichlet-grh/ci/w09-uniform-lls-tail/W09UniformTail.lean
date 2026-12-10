import W09Elementary

/-! Uniform LLS tail comparison, independent of the 336-cell grid.
The analytic LLS Theorem 1.1(1) under GRH is an external theorem, not proved here. -/
namespace FM06.W09.UniformTail
open FM06.W09
open scoped BigOperators
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem log5Bounds : (1609437912:ℝ)/1000000000 ≤ Real.log (5:ℝ) ∧
    Real.log (5:ℝ) ≤ (1609437913:ℝ)/1000000000 := by
  have h := atanhEnclosure ((1:ℝ)/9) (by norm_num) (by norm_num) 12
  rw [show (1+((1:ℝ)/9))/(1-((1:ℝ)/9)) = (5:ℝ)/(2:ℝ)^2 by norm_num] at h
  rw [Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [atanhSum,atanhTail,Finset.sum_range_succ] at h
  rcases h with ⟨hl,hu⟩
  rcases log2Precise with ⟨h2l,h2u⟩
  constructor <;> linarith

theorem log7Bounds : (1945910149:ℝ)/1000000000 ≤ Real.log (7:ℝ) ∧
    Real.log (7:ℝ) ≤ (1945910150:ℝ)/1000000000 := by
  have h := atanhEnclosure ((3:ℝ)/11) (by norm_num) (by norm_num) 12
  rw [show (1+((3:ℝ)/11))/(1-((3:ℝ)/11)) = (7:ℝ)/(2:ℝ)^2 by norm_num] at h
  rw [Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [atanhSum,atanhTail,Finset.sum_range_succ] at h
  rcases h with ⟨hl,hu⟩
  rcases log2Precise with ⟨h2l,h2u⟩
  constructor <;> linarith

theorem log11Bounds : (2397895272:ℝ)/1000000000 ≤ Real.log (11:ℝ) ∧
    Real.log (11:ℝ) ≤ (2397895273:ℝ)/1000000000 := by
  have h := atanhEnclosure ((3:ℝ)/19) (by norm_num) (by norm_num) 12
  rw [show (1+((3:ℝ)/19))/(1-((3:ℝ)/19)) = (11:ℝ)/(2:ℝ)^3 by norm_num] at h
  rw [Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [atanhSum,atanhTail,Finset.sum_range_succ] at h
  rcases h with ⟨hl,hu⟩
  rcases log2Precise with ⟨h2l,h2u⟩
  constructor <;> linarith

theorem log13Bounds : (2564949357:ℝ)/1000000000 ≤ Real.log (13:ℝ) ∧
    Real.log (13:ℝ) ≤ (2564949358:ℝ)/1000000000 := by
  have h := atanhEnclosure ((5:ℝ)/21) (by norm_num) (by norm_num) 12
  rw [show (1+((5:ℝ)/21))/(1-((5:ℝ)/21)) = (13:ℝ)/(2:ℝ)^3 by norm_num] at h
  rw [Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [atanhSum,atanhTail,Finset.sum_range_succ] at h
  rcases h with ⟨hl,hu⟩
  rcases log2Precise with ⟨h2l,h2u⟩
  constructor <;> linarith

theorem log17Bounds : (2833213344:ℝ)/1000000000 ≤ Real.log (17:ℝ) ∧
    Real.log (17:ℝ) ≤ (2833213345:ℝ)/1000000000 := by
  have h := atanhEnclosure ((1:ℝ)/33) (by norm_num) (by norm_num) 12
  rw [show (1+((1:ℝ)/33))/(1-((1:ℝ)/33)) = (17:ℝ)/(2:ℝ)^4 by norm_num] at h
  rw [Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [atanhSum,atanhTail,Finset.sum_range_succ] at h
  rcases h with ⟨hl,hu⟩
  rcases log2Precise with ⟨h2l,h2u⟩
  constructor <;> linarith

theorem log19Bounds : (2944438979:ℝ)/1000000000 ≤ Real.log (19:ℝ) ∧
    Real.log (19:ℝ) ≤ (2944438980:ℝ)/1000000000 := by
  have h := atanhEnclosure ((3:ℝ)/35) (by norm_num) (by norm_num) 12
  rw [show (1+((3:ℝ)/35))/(1-((3:ℝ)/35)) = (19:ℝ)/(2:ℝ)^4 by norm_num] at h
  rw [Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [atanhSum,atanhTail,Finset.sum_range_succ] at h
  rcases h with ⟨hl,hu⟩
  rcases log2Precise with ⟨h2l,h2u⟩
  constructor <;> linarith

theorem log23Bounds : (3135494215:ℝ)/1000000000 ≤ Real.log (23:ℝ) ∧
    Real.log (23:ℝ) ≤ (3135494216:ℝ)/1000000000 := by
  have h := atanhEnclosure ((7:ℝ)/39) (by norm_num) (by norm_num) 12
  rw [show (1+((7:ℝ)/39))/(1-((7:ℝ)/39)) = (23:ℝ)/(2:ℝ)^4 by norm_num] at h
  rw [Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [atanhSum,atanhTail,Finset.sum_range_succ] at h
  rcases h with ⟨hl,hu⟩
  rcases log2Precise with ⟨h2l,h2u⟩
  constructor <;> linarith

theorem log29Bounds : (3367295829:ℝ)/1000000000 ≤ Real.log (29:ℝ) ∧
    Real.log (29:ℝ) ≤ (3367295830:ℝ)/1000000000 := by
  have h := atanhEnclosure ((13:ℝ)/45) (by norm_num) (by norm_num) 12
  rw [show (1+((13:ℝ)/45))/(1-((13:ℝ)/45)) = (29:ℝ)/(2:ℝ)^4 by norm_num] at h
  rw [Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [atanhSum,atanhTail,Finset.sum_range_succ] at h
  rcases h with ⟨hl,hu⟩
  rcases log2Precise with ⟨h2l,h2u⟩
  constructor <;> linarith

theorem log31Bounds : (3433987204:ℝ)/1000000000 ≤ Real.log (31:ℝ) ∧
    Real.log (31:ℝ) ≤ (3433987205:ℝ)/1000000000 := by
  have h := atanhEnclosure ((15:ℝ)/47) (by norm_num) (by norm_num) 12
  rw [show (1+((15:ℝ)/47))/(1-((15:ℝ)/47)) = (31:ℝ)/(2:ℝ)^4 by norm_num] at h
  rw [Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [atanhSum,atanhTail,Finset.sum_range_succ] at h
  rcases h with ⟨hl,hu⟩
  rcases log2Precise with ⟨h2l,h2u⟩
  constructor <;> linarith

theorem log37Bounds : (3610917912:ℝ)/1000000000 ≤ Real.log (37:ℝ) ∧
    Real.log (37:ℝ) ≤ (3610917913:ℝ)/1000000000 := by
  have h := atanhEnclosure ((5:ℝ)/69) (by norm_num) (by norm_num) 12
  rw [show (1+((5:ℝ)/69))/(1-((5:ℝ)/69)) = (37:ℝ)/(2:ℝ)^5 by norm_num] at h
  rw [Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [atanhSum,atanhTail,Finset.sum_range_succ] at h
  rcases h with ⟨hl,hu⟩
  rcases log2Precise with ⟨h2l,h2u⟩
  constructor <;> linarith

theorem log41Bounds : (3713572066:ℝ)/1000000000 ≤ Real.log (41:ℝ) ∧
    Real.log (41:ℝ) ≤ (3713572067:ℝ)/1000000000 := by
  have h := atanhEnclosure ((9:ℝ)/73) (by norm_num) (by norm_num) 12
  rw [show (1+((9:ℝ)/73))/(1-((9:ℝ)/73)) = (41:ℝ)/(2:ℝ)^5 by norm_num] at h
  rw [Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [atanhSum,atanhTail,Finset.sum_range_succ] at h
  rcases h with ⟨hl,hu⟩
  rcases log2Precise with ⟨h2l,h2u⟩
  constructor <;> linarith

theorem log43Bounds : (3761200115:ℝ)/1000000000 ≤ Real.log (43:ℝ) ∧
    Real.log (43:ℝ) ≤ (3761200116:ℝ)/1000000000 := by
  have h := atanhEnclosure ((11:ℝ)/75) (by norm_num) (by norm_num) 12
  rw [show (1+((11:ℝ)/75))/(1-((11:ℝ)/75)) = (43:ℝ)/(2:ℝ)^5 by norm_num] at h
  rw [Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [atanhSum,atanhTail,Finset.sum_range_succ] at h
  rcases h with ⟨hl,hu⟩
  rcases log2Precise with ⟨h2l,h2u⟩
  constructor <;> linarith

theorem log47Bounds : (3850147601:ℝ)/1000000000 ≤ Real.log (47:ℝ) ∧
    Real.log (47:ℝ) ≤ (3850147602:ℝ)/1000000000 := by
  have h := atanhEnclosure ((15:ℝ)/79) (by norm_num) (by norm_num) 12
  rw [show (1+((15:ℝ)/79))/(1-((15:ℝ)/79)) = (47:ℝ)/(2:ℝ)^5 by norm_num] at h
  rw [Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [atanhSum,atanhTail,Finset.sum_range_succ] at h
  rcases h with ⟨hl,hu⟩
  rcases log2Precise with ⟨h2l,h2u⟩
  constructor <;> linarith

theorem log53Bounds : (3970291913:ℝ)/1000000000 ≤ Real.log (53:ℝ) ∧
    Real.log (53:ℝ) ≤ (3970291914:ℝ)/1000000000 := by
  have h := atanhEnclosure ((21:ℝ)/85) (by norm_num) (by norm_num) 12
  rw [show (1+((21:ℝ)/85))/(1-((21:ℝ)/85)) = (53:ℝ)/(2:ℝ)^5 by norm_num] at h
  rw [Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [atanhSum,atanhTail,Finset.sum_range_succ] at h
  rcases h with ⟨hl,hu⟩
  rcases log2Precise with ⟨h2l,h2u⟩
  constructor <;> linarith

theorem log59Bounds : (4077537443:ℝ)/1000000000 ≤ Real.log (59:ℝ) ∧
    Real.log (59:ℝ) ≤ (4077537444:ℝ)/1000000000 := by
  have h := atanhEnclosure ((27:ℝ)/91) (by norm_num) (by norm_num) 12
  rw [show (1+((27:ℝ)/91))/(1-((27:ℝ)/91)) = (59:ℝ)/(2:ℝ)^5 by norm_num] at h
  rw [Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [atanhSum,atanhTail,Finset.sum_range_succ] at h
  rcases h with ⟨hl,hu⟩
  rcases log2Precise with ⟨h2l,h2u⟩
  constructor <;> linarith

theorem log61Bounds : (4110873864:ℝ)/1000000000 ≤ Real.log (61:ℝ) ∧
    Real.log (61:ℝ) ≤ (4110873865:ℝ)/1000000000 := by
  have h := atanhEnclosure ((29:ℝ)/93) (by norm_num) (by norm_num) 12
  rw [show (1+((29:ℝ)/93))/(1-((29:ℝ)/93)) = (61:ℝ)/(2:ℝ)^5 by norm_num] at h
  rw [Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [atanhSum,atanhTail,Finset.sum_range_succ] at h
  rcases h with ⟨hl,hu⟩
  rcases log2Precise with ⟨h2l,h2u⟩
  constructor <;> linarith

theorem log67Bounds : (4204692619:ℝ)/1000000000 ≤ Real.log (67:ℝ) ∧
    Real.log (67:ℝ) ≤ (4204692620:ℝ)/1000000000 := by
  have h := atanhEnclosure ((3:ℝ)/131) (by norm_num) (by norm_num) 12
  rw [show (1+((3:ℝ)/131))/(1-((3:ℝ)/131)) = (67:ℝ)/(2:ℝ)^6 by norm_num] at h
  rw [Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [atanhSum,atanhTail,Finset.sum_range_succ] at h
  rcases h with ⟨hl,hu⟩
  rcases log2Precise with ⟨h2l,h2u⟩
  constructor <;> linarith

theorem log58Bounds : (4060443010:ℝ)/1000000000 ≤ Real.log (58:ℝ) ∧
    Real.log (58:ℝ) ≤ (4060443011:ℝ)/1000000000 := by
  have h := atanhEnclosure ((13:ℝ)/45) (by norm_num) (by norm_num) 12
  rw [show (1+((13:ℝ)/45))/(1-((13:ℝ)/45)) = (58:ℝ)/(2:ℝ)^5 by norm_num] at h
  rw [Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [atanhSum,atanhTail,Finset.sum_range_succ] at h
  rcases h with ⟨hl,hu⟩
  rcases log2Precise with ⟨h2l,h2u⟩
  constructor <;> linarith

theorem log71Bounds : (4262679877:ℝ)/1000000000 ≤ Real.log (71:ℝ) ∧
    Real.log (71:ℝ) ≤ (4262679878:ℝ)/1000000000 := by
  have h := atanhEnclosure ((7:ℝ)/135) (by norm_num) (by norm_num) 12
  rw [show (1+((7:ℝ)/135))/(1-((7:ℝ)/135)) = (71:ℝ)/(2:ℝ)^6 by norm_num] at h
  rw [Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [atanhSum,atanhTail,Finset.sum_range_succ] at h
  rcases h with ⟨hl,hu⟩
  rcases log2Precise with ⟨h2l,h2u⟩
  constructor <;> linarith

def smallPrimes : Finset ℕ := {2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67}

theorem smallPrimesExact : smallPrimes = (Finset.range 71).filter Nat.Prime := by
  decide +kernel

theorem smallPrimesMem (p : ℕ) : p∈smallPrimes ↔ p<71 ∧ p.Prime := by
  rw [smallPrimesExact]
  simp

theorem smallPrimesCard : smallPrimes.card=19 := by decide

theorem smallPrimesMax {p : ℕ} (hp : p∈smallPrimes) : p≤67 := by
  simp [smallPrimes] at hp
  omega

theorem smallLogLower : (57.32:ℝ) ≤ ∑ p∈smallPrimes, Real.log (p:ℝ) := by
  norm_num [smallPrimes,Finset.sum_insert]
  linarith only [log2Bounds.1,log3Bounds.1,log5Bounds.1,log7Bounds.1,log11Bounds.1,log13Bounds.1,log17Bounds.1,log19Bounds.1,log23Bounds.1,log29Bounds.1,log31Bounds.1,log37Bounds.1,log41Bounds.1,log43Bounds.1,log47Bounds.1,log53Bounds.1,log59Bounds.1,log61Bounds.1,log67Bounds.1]

theorem smallRatioUpper : (∑ p∈smallPrimes, Real.log (p:ℝ)/((p:ℝ)-1)) ≤ (3.786:ℝ) := by
  norm_num [smallPrimes,Finset.sum_insert]
  linarith only [log2Bounds.2,log3Bounds.2,log5Bounds.2,log7Bounds.2,log11Bounds.2,log13Bounds.2,log17Bounds.2,log19Bounds.2,log23Bounds.2,log29Bounds.2,log31Bounds.2,log37Bounds.2,log41Bounds.2,log43Bounds.2,log47Bounds.2,log53Bounds.2,log59Bounds.2,log61Bounds.2,log67Bounds.2]

theorem logRatioMono {a b : ℝ} (ha : 1<a) (hab : a≤b) :
    Real.log b/(b-1) ≤ Real.log a/(a-1) := by
  have ha0 : 0<a := by linarith
  have hb0 : 0<b := by linarith
  have h1 := Real.log_le_sub_one_of_pos (div_pos hb0 ha0)
  rw [Real.log_div hb0.ne' ha0.ne'] at h1
  have h2 := Real.log_le_sub_one_of_pos (inv_pos.mpr ha0)
  rw [Real.log_inv] at h2
  have h3 : (a-1)/a ≤ Real.log a := by
    rw [show (a-1)/a = 1-a⁻¹ by field_simp [ha0.ne']]
    linarith
  have h4 := (div_le_iff₀ ha0).1 h3
  have hr : 1/a ≤ Real.log a/(a-1) := by
    apply (div_le_div_iff₀ ha0 (by linarith : 0<a-1)).2
    nlinarith only [h4]
  have hu := mul_le_mul_of_nonneg_right hr (sub_nonneg.mpr hab)
  have hdiv : (b-a)/a = b/a-1 := by field_simp [ha0.ne']
  have hstep : Real.log b ≤ Real.log a+(Real.log a/(a-1))*(b-a) := by
    have he : (1/a)*(b-a)=(b-a)/a := by ring
    rw [he] at hu
    linarith only [h1,hu,hdiv]
  apply (div_le_iff₀ (by linarith : 0<b-1)).2
  calc
    Real.log b ≤ Real.log a+(Real.log a/(a-1))*(b-a) := hstep
    _ = (Real.log a/(a-1))*(b-1) := by field_simp [show a-1≠0 by linarith]; ring

/-- Finite affine majorant via the positive deviations on a fixed small set. -/
theorem sumDeviation (s t : Finset ℕ) (f : ℕ→ℝ) (c : ℝ)
    (hout : ∀ p∈s, p∉t → f p≤c)
    (hin : ∀ p∈t, c≤f p) :
    (∑ p∈s, f p) ≤ (s.card:ℝ)*c + ∑ p∈t, (f p-c) := by
  classical
  have h1 : (∑ p∈s, (f p-c)) ≤ ∑ p∈s, if p∈t then f p-c else 0 := by
    apply Finset.sum_le_sum
    intro p hp
    by_cases ht : p∈t
    · simp [ht]
    · simpa [ht] using sub_nonpos.mpr (hout p hp ht)
  have h2 : (∑ p∈s.filter (fun p=>p∈t), (f p-c)) ≤ ∑ p∈t, (f p-c) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro p hp
      exact (Finset.mem_filter.mp hp).2
    · intro p hp _
      exact sub_nonneg.mpr (hin p hp)
  rw [Finset.sum_filter] at h2
  have h := h1.trans h2
  simp only [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul] at h ⊢
  linarith only [h]

theorem primeCountBound (s : Finset ℕ) (L : ℝ) (hL : 58≤L)
    (hs : ∀ p∈s, p.Prime) (hlog : (∑ p∈s, Real.log (p:ℝ))≤L) :
    (s.card:ℝ)/L ≤ 19/58 := by
  have hL0 : 0<L := by linarith
  apply (div_le_iff₀ hL0).2
  by_cases hk : s.card≤19
  · have hk' : (s.card:ℝ)≤19 := by exact_mod_cast hk
    linarith
  · have hk' : (20:ℝ)≤(s.card:ℝ) := by exact_mod_cast (show 20 ≤ s.card by omega)
    have hd := sumDeviation s smallPrimes (fun p=>-Real.log (p:ℝ)) (-Real.log 71)
      (by
        intro p hp hnot
        have h71 : 71≤p := by
          by_contra hn
          exact hnot ((smallPrimesMem p).mpr ⟨by omega,hs p hp⟩)
        have hlog' := Real.log_le_log (by norm_num : (0:ℝ)<71) (show (71:ℝ)≤p by exact_mod_cast h71)
        linarith)
      (by
        intro p hp
        have hpp := (smallPrimesMem p).mp hp
        have hpos : (0:ℝ)<p := by exact_mod_cast hpp.2.pos
        have hlog' := Real.log_le_log hpos (show (p:ℝ)≤71 by exact_mod_cast hpp.1.le)
        linarith)
    simp only [Finset.sum_sub_distrib,Finset.sum_neg_distrib,Finset.sum_const,nsmul_eq_mul,smallPrimesCard] at hd
    norm_num at hd
    have hl71 : (4.262:ℝ)≤Real.log 71 := by linarith [log71Bounds.1]
    have hm := mul_le_mul_of_nonneg_left hl71 (show 0≤(s.card:ℝ)-19 by linarith)
    nlinarith only [hd,hlog,smallLogLower,hm,hk']

theorem primeWeightedBound (s : Finset ℕ) (hs : ∀ p∈s, p.Prime) :
    (∑ p∈s, Real.log (p:ℝ)/((p:ℝ)-1)) ≤ 3.786+0.061*((s.card:ℝ)-19) := by
  have hd := sumDeviation s smallPrimes (fun p=>Real.log (p:ℝ)/((p:ℝ)-1)) 0.061
    (by
      intro p hp hnot
      have h71 : 71≤p := by
        by_contra hn
        exact hnot ((smallPrimesMem p).mpr ⟨by omega,hs p hp⟩)
      have h := logRatioMono (by norm_num : (1:ℝ)<71) (show (71:ℝ)≤p by exact_mod_cast h71)
      have h' : Real.log 71/((71:ℝ)-1)≤0.061 := by linarith [log71Bounds.2]
      exact h.trans h')
    (by
      intro p hp
      have hp2 := (smallPrimesMem p).mp hp
      have h1 : (1:ℝ)<p := by exact_mod_cast hp2.2.one_lt
      have h := logRatioMono h1 (show (p:ℝ)≤67 by exact_mod_cast smallPrimesMax hp)
      have h' : (0.061:ℝ)≤Real.log 67/((67:ℝ)-1) := by linarith [log67Bounds.1]
      exact h'.trans h)
  simp only [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,smallPrimesCard] at hd
  norm_num at hd
  linarith only [hd,smallRatioUpper]

theorem logRatios58 (L : ℝ) (hL : 58≤L) :
    Real.log L/L ≤ Real.log 58/58 ∧
    (Real.log L)^2/L ≤ (Real.log 58)^2/58 := by
  let u := Real.sqrt (L/58)
  have hu : 1≤u := by
    dsimp [u]
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith)
  have hu0 : 0<u := by linarith
  have hLu : L=58*u^2 := by
    dsimp [u]
    rw [Real.sq_sqrt (by linarith : 0≤L/58)]
    ring
  have hlog : Real.log L=Real.log 58+2*Real.log u := by
    rw [hLu,Real.log_mul (by norm_num) (by positivity),Real.log_pow]
    norm_num
  have hlogu := Real.log_le_sub_one_of_pos hu0
  have h58 : (2:ℝ)≤Real.log 58 := by linarith [log58Bounds.1]
  have hp := mul_nonneg (show 0≤u-1 by linarith) (show 0≤Real.log 58-2 by linarith)
  have hc : Real.log L≤Real.log 58*u := by nlinarith only [hlog,hlogu,hp]
  have hu2 : u≤u^2 := by nlinarith only [mul_nonneg (le_of_lt hu0) (show 0≤u-1 by linarith)]
  have hc2 := hc.trans (mul_le_mul_of_nonneg_left hu2 (show 0≤Real.log 58 by linarith))
  have hL0 : 0<L := by linarith
  have hln : 0≤Real.log L := Real.log_nonneg (by linarith)
  have hsq := mul_le_mul hc hc hln (by positivity : 0≤Real.log 58*u)
  constructor
  · apply (div_le_iff₀ hL0).2
    calc
      Real.log L ≤ Real.log 58*u^2 := hc2
      _ = Real.log 58/58*L := by rw [hLu]; ring
  · apply (div_le_iff₀ hL0).2
    calc
      (Real.log L)^2 ≤ (Real.log 58*u)^2 := by simpa [pow_two] using hsq
      _ = (Real.log 58)^2/58*L := by rw [hLu]; ring

noncomputable def llsB (L k S : ℝ) : ℝ :=
  max 0 (2*Real.log L+3+2*k*(Real.log L)^2/L-
    2*max 0 (2*Real.log L-8/5-S))

theorem uniformRatio (L k S : ℝ) (hL : 58≤L) (hk0 : 0≤k)
    (hk : k/L≤19/58) (hS : S≤3.786+0.061*(k-19)) :
    llsB L k S/L ≤ 0.284 := by
  have hL0 : 0<L := by linarith
  have hlog := (show (4.06:ℝ)≤Real.log 58 by linarith [log58Bounds.1]).trans
    (Real.log_le_log (by norm_num : (0:ℝ)<58) hL)
  have hl58 : Real.log 58≤(4.061:ℝ) := by linarith [log58Bounds.2]
  have hsq := mul_le_mul hl58 hl58 (Real.log_nonneg (by norm_num)) (by norm_num : (0:ℝ)≤4.061)
  have hlog2 : (Real.log L)^2/L≤(4.061:ℝ)^2/58 := by
    have h := (logRatios58 L hL).2
    have h' := div_le_div_of_nonneg_right hsq (by norm_num : (0:ℝ)≤58)
    exact h.trans (by simpa [pow_two] using h')
  have hterm := mul_le_mul hk hlog2 (by positivity : 0≤(Real.log L)^2/L) (by norm_num : (0:ℝ)≤19/58)
  have hconst : (31/5+2*3.786-38*0.061-2*Real.log L)/L ≤ (3.334:ℝ)/58 := by
    calc
      _ ≤ (3.334:ℝ)/L := div_le_div_of_nonneg_right (by linarith) hL0.le
      _ ≤ (3.334:ℝ)/58 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hL
  have hraw : 2*Real.log L+3+2*k*(Real.log L)^2/L-
      2*max 0 (2*Real.log L-8/5-S) ≤
      (31/5+2*3.786-38*0.061-2*Real.log L)+2*0.061*k+2*k*(Real.log L)^2/L := by
    linarith only [hS,le_max_right (0:ℝ) (2*Real.log L-8/5-S)]
  have hbound : (2*Real.log L+3+2*k*(Real.log L)^2/L-
      2*max 0 (2*Real.log L-8/5-S))/L ≤ (0.284:ℝ) := by
    calc
      _ ≤ ((31/5+2*3.786-38*0.061-2*Real.log L)+2*0.061*k+2*k*(Real.log L)^2/L)/L :=
        div_le_div_of_nonneg_right hraw hL0.le
      _ = (31/5+2*3.786-38*0.061-2*Real.log L)/L+2*0.061*(k/L)+2*(k/L)*((Real.log L)^2/L) := by ring
      _ ≤ (0.284:ℝ) := by nlinarith only [hconst,hk,hterm]
  apply (div_le_iff₀ hL0).2
  unfold llsB
  apply max_le
  · positivity
  · exact (div_le_iff₀ hL0).1 hbound

theorem uniformStrict (s : Finset ℕ) (L : ℝ) (hL : 58≤L)
    (hs : ∀ p∈s, p.Prime) (hlog : (∑ p∈s, Real.log (p:ℝ))≤L) :
    (L+llsB L s.card (∑ p∈s, Real.log (p:ℝ)/((p:ℝ)-1)))^2 < sharpConstant*L^2 := by
  let k : ℝ := s.card
  let S : ℝ := ∑ p∈s, Real.log (p:ℝ)/((p:ℝ)-1)
  let b := llsB L k S
  have hL0 : 0<L := by linarith
  have hb0 : 0≤b := le_max_left _ _
  have hratio : b/L≤0.284 := uniformRatio L k S hL (by positivity)
    (primeCountBound s L hL hs hlog) (primeWeightedBound s hs)
  have hb := (div_le_iff₀ hL0).1 hratio
  have hsum : L+b≤(1.284:ℝ)*L := by linarith
  have hsq := mul_le_mul hsum hsum (show 0≤L+b by linarith) (by positivity : 0≤(1.284:ℝ)*L)
  have h3 := log3Bounds.2
  have h3s := mul_le_mul h3 h3 (Real.log_nonneg (by norm_num : (1:ℝ)≤3)) (by norm_num : 0≤(1098612289:ℝ)/1000000000)
  have hc : (1.284:ℝ)^2 < sharpConstant := by
    unfold sharpConstant
    apply (lt_div_iff₀ (sq_pos_of_pos (Real.log_pos (by norm_num)))).2
    nlinarith only [h3s]
  change (L+b)^2 < sharpConstant*L^2
  calc
    (L+b)^2 ≤ ((1.284:ℝ)*L)^2 := by simpa [pow_two] using hsq
    _ = (1.284:ℝ)^2*L^2 := by ring
    _ < sharpConstant*L^2 := mul_lt_mul_of_pos_right hc (sq_pos_of_pos hL0)

theorem primeLogLe (q : ℕ) (hq : 0<q) :
    (∑ p∈q.primeFactors, Real.log (p:ℝ)) ≤ Real.log (q:ℝ) := by
  have hprod := Nat.le_of_dvd hq (Nat.prod_primeFactors_dvd q)
  have hcast : (∏ p∈q.primeFactors, (p:ℝ)) ≤ (q:ℝ) := by
    have h' : ((∏ p∈q.primeFactors, p : ℕ):ℝ) ≤ (q:ℝ) := by exact_mod_cast hprod
    simpa only [Nat.cast_prod] using h'
  have hpos : 0<(∏ p∈q.primeFactors, (p:ℝ)) := by
    apply Finset.prod_pos
    intro p hp
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
  rw [← Real.log_prod (fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero)]
  exact Real.log_le_log hpos hcast

theorem uniformLLSTail (q : ℕ) (hL : 58≤Real.log (q:ℝ)) :
    (Real.log (q:ℝ)+llsB (Real.log (q:ℝ)) q.primeFactors.card
      (∑ p∈q.primeFactors, Real.log (p:ℝ)/((p:ℝ)-1)))^2 < sharpBound q := by
  have hq : 0<q := by
    by_contra h
    have he : q=0 := by omega
    simp [he] at hL
    linarith
  exact uniformStrict q.primeFactors (Real.log (q:ℝ)) hL
    (fun _ hp=>Nat.prime_of_mem_primeFactors hp) (primeLogLe q hq)

theorem tailQGe3000 (q : ℕ) (hL : 58≤Real.log (q:ℝ)) : 3000≤q := by
  have hq : 0<q := by
    by_contra h
    have he : q=0 := by omega
    simp [he] at hL
    linarith
  by_contra h
  have hle : (q:ℝ)≤(2:ℝ)^12 := by
    have hq' : q≤4096 := by omega
    exact_mod_cast hq'
  have hl := Real.log_le_log (show (0:ℝ)<q by exact_mod_cast hq) hle
  rw [Real.log_pow] at hl
  norm_num at hl
  linarith only [hl,hL,log2Precise.2]


#print axioms log5Bounds
#print axioms log7Bounds
#print axioms log11Bounds
#print axioms log13Bounds
#print axioms log17Bounds
#print axioms log19Bounds
#print axioms log23Bounds
#print axioms log29Bounds
#print axioms log31Bounds
#print axioms log37Bounds
#print axioms log41Bounds
#print axioms log43Bounds
#print axioms log47Bounds
#print axioms log53Bounds
#print axioms log59Bounds
#print axioms log61Bounds
#print axioms log67Bounds
#print axioms log58Bounds
#print axioms log71Bounds
#print axioms smallPrimes
#print axioms smallPrimesExact
#print axioms smallPrimesMem
#print axioms smallPrimesCard
#print axioms smallPrimesMax
#print axioms smallLogLower
#print axioms smallRatioUpper
#print axioms logRatioMono
#print axioms sumDeviation
#print axioms primeCountBound
#print axioms primeWeightedBound
#print axioms logRatios58
#print axioms llsB
#print axioms uniformRatio
#print axioms uniformStrict
#print axioms primeLogLe
#print axioms uniformLLSTail
#print axioms tailQGe3000
end FM06.W09.UniformTail

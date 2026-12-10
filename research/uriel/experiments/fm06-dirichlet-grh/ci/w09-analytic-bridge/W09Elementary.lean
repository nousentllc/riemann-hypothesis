import Mathlib

/-! W09: exact elementary real-arithmetic bridges. These do not prove the
explicit formula, Arb special-function enclosures, LLS, or GRH. -/
namespace FM06.W09
open scoped BigOperators
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def atanhSum (x : ℝ) (N : ℕ) : ℝ :=
  ∑ i ∈ Finset.range N, x ^ (2*i+1) / (2*i+1)
def atanhTail (x : ℝ) (N : ℕ) : ℝ :=
  x ^ (2*N+1) / (1-x^2)

theorem atanhEnclosure (x : ℝ) (h0 : 0 ≤ x) (h1 : x < 1) (N : ℕ) :
    2*atanhSum x N - 2*atanhTail x N ≤ Real.log ((1+x)/(1-x)) ∧
      Real.log ((1+x)/(1-x)) ≤ 2*atanhSum x N + 2*atanhTail x N := by
  have h := Real.sum_range_sub_log_div_le (x:=x) (by simpa [abs_of_nonneg h0] using h1) N
  rw [abs_of_nonneg h0] at h
  rcases abs_le.mp h with ⟨hlo,hhi⟩
  unfold atanhSum at *
  unfold atanhTail
  constructor <;> linarith

theorem log2Precise : (693147180559945:ℝ)/1000000000000000 ≤ Real.log 2 ∧
    Real.log 2 ≤ (693147180559946:ℝ)/1000000000000000 := by
  have h := atanhEnclosure (1/3:ℝ) (by norm_num) (by norm_num) 20
  rw [show (1+(1/3:ℝ))/(1-(1/3:ℝ)) = (2:ℝ) by norm_num] at h
  norm_num [atanhSum,atanhTail,Finset.sum_range_succ] at h
  rcases h with ⟨hl,hu⟩
  constructor <;> linarith

theorem log2Bounds : (693147180:ℝ)/1000000000 ≤ Real.log 2 ∧
    Real.log 2 ≤ (693147181:ℝ)/1000000000 := by
  constructor <;> linarith [log2Precise.1,log2Precise.2]

theorem log3Bounds : (1098612288:ℝ)/1000000000 ≤ Real.log (3:ℝ) ∧
    Real.log (3:ℝ) ≤ (1098612289:ℝ)/1000000000 := by
  have h := atanhEnclosure ((1:ℝ)/5) (by norm_num) (by norm_num) 12
  rw [show (1+((1:ℝ)/5))/(1-((1:ℝ)/5)) = (3:ℝ)/(2:ℝ)^1 by norm_num] at h
  rw [Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [atanhSum,atanhTail,Finset.sum_range_succ] at h
  rcases h with ⟨hl,hu⟩
  rcases log2Precise with ⟨h2l,h2u⟩
  constructor <;> linarith

theorem log4Bounds : (1386294361:ℝ)/1000000000 ≤ Real.log (4:ℝ) ∧
    Real.log (4:ℝ) ≤ (1386294362:ℝ)/1000000000 := by
  have h := atanhEnclosure ((0:ℝ)/1) (by norm_num) (by norm_num) 12
  rw [show (1+((0:ℝ)/1))/(1-((0:ℝ)/1)) = (4:ℝ)/(2:ℝ)^2 by norm_num] at h
  rw [Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [atanhSum,atanhTail,Finset.sum_range_succ] at h
  rcases h with ⟨hl,hu⟩
  rcases log2Precise with ⟨h2l,h2u⟩
  constructor <;> linarith

theorem log6Bounds : (1791759469:ℝ)/1000000000 ≤ Real.log (6:ℝ) ∧
    Real.log (6:ℝ) ≤ (1791759470:ℝ)/1000000000 := by
  have h := atanhEnclosure ((1:ℝ)/5) (by norm_num) (by norm_num) 12
  rw [show (1+((1:ℝ)/5))/(1-((1:ℝ)/5)) = (6:ℝ)/(2:ℝ)^2 by norm_num] at h
  rw [Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [atanhSum,atanhTail,Finset.sum_range_succ] at h
  rcases h with ⟨hl,hu⟩
  rcases log2Precise with ⟨h2l,h2u⟩
  constructor <;> linarith

theorem log12Bounds : (2484906649:ℝ)/1000000000 ≤ Real.log (12:ℝ) ∧
    Real.log (12:ℝ) ≤ (2484906650:ℝ)/1000000000 := by
  have h := atanhEnclosure ((1:ℝ)/5) (by norm_num) (by norm_num) 12
  rw [show (1+((1:ℝ)/5))/(1-((1:ℝ)/5)) = (12:ℝ)/(2:ℝ)^3 by norm_num] at h
  rw [Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [atanhSum,atanhTail,Finset.sum_range_succ] at h
  rcases h with ⟨hl,hu⟩
  rcases log2Precise with ⟨h2l,h2u⟩
  constructor <;> linarith

theorem log20Bounds : (2995732273:ℝ)/1000000000 ≤ Real.log (20:ℝ) ∧
    Real.log (20:ℝ) ≤ (2995732274:ℝ)/1000000000 := by
  have h := atanhEnclosure ((1:ℝ)/9) (by norm_num) (by norm_num) 12
  rw [show (1+((1:ℝ)/9))/(1-((1:ℝ)/9)) = (20:ℝ)/(2:ℝ)^4 by norm_num] at h
  rw [Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [atanhSum,atanhTail,Finset.sum_range_succ] at h
  rcases h with ⟨hl,hu⟩
  rcases log2Precise with ⟨h2l,h2u⟩
  constructor <;> linarith

theorem log70Bounds : (4248495242:ℝ)/1000000000 ≤ Real.log (70:ℝ) ∧
    Real.log (70:ℝ) ≤ (4248495243:ℝ)/1000000000 := by
  have h := atanhEnclosure ((3:ℝ)/67) (by norm_num) (by norm_num) 12
  rw [show (1+((3:ℝ)/67))/(1-((3:ℝ)/67)) = (70:ℝ)/(2:ℝ)^6 by norm_num] at h
  rw [Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [atanhSum,atanhTail,Finset.sum_range_succ] at h
  rcases h with ⟨hl,hu⟩
  rcases log2Precise with ⟨h2l,h2u⟩
  constructor <;> linarith

theorem log100Bounds : (4605170185:ℝ)/1000000000 ≤ Real.log (100:ℝ) ∧
    Real.log (100:ℝ) ≤ (4605170187:ℝ)/1000000000 := by
  have h := atanhEnclosure ((9:ℝ)/41) (by norm_num) (by norm_num) 12
  rw [show (1+((9:ℝ)/41))/(1-((9:ℝ)/41)) = (100:ℝ)/(2:ℝ)^6 by norm_num] at h
  rw [Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [atanhSum,atanhTail,Finset.sum_range_succ] at h
  rcases h with ⟨hl,hu⟩
  rcases log2Precise with ⟨h2l,h2u⟩
  constructor <;> linarith

theorem log714Bounds : (6570882962:ℝ)/1000000000 ≤ Real.log (714:ℝ) ∧
    Real.log (714:ℝ) ≤ (6570882963:ℝ)/1000000000 := by
  have h := atanhEnclosure ((101:ℝ)/613) (by norm_num) (by norm_num) 12
  rw [show (1+((101:ℝ)/613))/(1-((101:ℝ)/613)) = (714:ℝ)/(2:ℝ)^9 by norm_num] at h
  rw [Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [atanhSum,atanhTail,Finset.sum_range_succ] at h
  rcases h with ⟨hl,hu⟩
  rcases log2Precise with ⟨h2l,h2u⟩
  constructor <;> linarith

theorem log22902Bounds : (10038979521:ℝ)/1000000000 ≤ Real.log (22902:ℝ) ∧
    Real.log (22902:ℝ) ≤ (10038979523:ℝ)/1000000000 := by
  have h := atanhEnclosure ((3259:ℝ)/19643) (by norm_num) (by norm_num) 12
  rw [show (1+((3259:ℝ)/19643))/(1-((3259:ℝ)/19643)) = (22902:ℝ)/(2:ℝ)^14 by norm_num] at h
  rw [Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [atanhSum,atanhTail,Finset.sum_range_succ] at h
  rcases h with ⟨hl,hu⟩
  rcases log2Precise with ⟨h2l,h2u⟩
  constructor <;> linarith

theorem log10000001Bounds : (16118095750:ℝ)/1000000000 ≤ Real.log (10000001:ℝ) ∧
    Real.log (10000001:ℝ) ≤ (16118095752:ℝ)/1000000000 := by
  have h := atanhEnclosure ((1611393:ℝ)/18388609) (by norm_num) (by norm_num) 12
  rw [show (1+((1611393:ℝ)/18388609))/(1-((1611393:ℝ)/18388609)) = (10000001:ℝ)/(2:ℝ)^23 by norm_num] at h
  rw [Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  norm_num [atanhSum,atanhTail,Finset.sum_range_succ] at h
  rcases h with ⟨hl,hu⟩
  rcases log2Precise with ⟨h2l,h2u⟩
  constructor <;> linarith

def sharpConstant : ℝ := 2 / (Real.log 3)^2
def sharpBound (n : ℕ) : ℝ := sharpConstant * (Real.log (n:ℝ))^2

theorem sharpAtThree : sharpBound 3 = 2 := by
  unfold sharpBound sharpConstant
  norm_num
  have h : Real.log (3:ℝ) ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  field_simp

theorem endpointTransfer {A n y : ℕ} (hA : 1≤A) (hn : A≤n)
    (h : (y:ℝ)*(Real.log 3)^2 < 2*(Real.log (A:ℝ))^2) :
    (y:ℝ) < sharpBound n := by
  have hA' : (1:ℝ) ≤ (A:ℝ) := by exact_mod_cast hA
  have hn' : (A:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  have hl := Real.log_le_log (show (0:ℝ)<(A:ℝ) by linarith) hn'
  have h0 := Real.log_nonneg hA'
  have hn0 : 0 ≤ Real.log (n:ℝ) := h0.trans hl
  have hsq := mul_le_mul hl hl h0 hn0
  have hpos : 0 < (Real.log (3:ℝ))^2 := sq_pos_of_pos (Real.log_pos (by norm_num))
  unfold sharpBound sharpConstant
  rw [div_mul_eq_mul_div]
  apply (lt_div_iff₀ hpos).2
  nlinarith only [h,hsq]

theorem endpoint4 : (3:ℝ)*(Real.log 3)^2 < 2*(Real.log (4:ℝ))^2 := by
  have h3 := log3Bounds.2
  have hA := log4Bounds.1
  have h3nonneg : 0 ≤ Real.log (3:ℝ) := Real.log_nonneg (by norm_num)
  have hAnonnegg : 0 ≤ Real.log (4:ℝ) := Real.log_nonneg (by norm_num)
  have hs3 := mul_le_mul h3 h3 h3nonneg (by norm_num : 0 ≤ (1098612289:ℝ)/1000000000)
  have hsA := mul_le_mul hA hA (by norm_num : 0 ≤ (1386294361:ℝ)/1000000000) hAnonnegg
  nlinarith only [hs3,hsA]

theorem band4 {n : ℕ} (hn : 4≤n) : (3:ℝ) < sharpBound n := by
  exact endpointTransfer (A:=4) (y:=3) (by decide) hn endpoint4

theorem endpoint6 : (5:ℝ)*(Real.log 3)^2 < 2*(Real.log (6:ℝ))^2 := by
  have h3 := log3Bounds.2
  have hA := log6Bounds.1
  have h3nonneg : 0 ≤ Real.log (3:ℝ) := Real.log_nonneg (by norm_num)
  have hAnonnegg : 0 ≤ Real.log (6:ℝ) := Real.log_nonneg (by norm_num)
  have hs3 := mul_le_mul h3 h3 h3nonneg (by norm_num : 0 ≤ (1098612289:ℝ)/1000000000)
  have hsA := mul_le_mul hA hA (by norm_num : 0 ≤ (1791759469:ℝ)/1000000000) hAnonnegg
  nlinarith only [hs3,hsA]

theorem band6 {n : ℕ} (hn : 6≤n) : (5:ℝ) < sharpBound n := by
  exact endpointTransfer (A:=6) (y:=5) (by decide) hn endpoint6

theorem endpoint12 : (7:ℝ)*(Real.log 3)^2 < 2*(Real.log (12:ℝ))^2 := by
  have h3 := log3Bounds.2
  have hA := log12Bounds.1
  have h3nonneg : 0 ≤ Real.log (3:ℝ) := Real.log_nonneg (by norm_num)
  have hAnonnegg : 0 ≤ Real.log (12:ℝ) := Real.log_nonneg (by norm_num)
  have hs3 := mul_le_mul h3 h3 h3nonneg (by norm_num : 0 ≤ (1098612289:ℝ)/1000000000)
  have hsA := mul_le_mul hA hA (by norm_num : 0 ≤ (2484906649:ℝ)/1000000000) hAnonnegg
  nlinarith only [hs3,hsA]

theorem band12 {n : ℕ} (hn : 12≤n) : (7:ℝ) < sharpBound n := by
  exact endpointTransfer (A:=12) (y:=7) (by decide) hn endpoint12

theorem endpoint20 : (13:ℝ)*(Real.log 3)^2 < 2*(Real.log (20:ℝ))^2 := by
  have h3 := log3Bounds.2
  have hA := log20Bounds.1
  have h3nonneg : 0 ≤ Real.log (3:ℝ) := Real.log_nonneg (by norm_num)
  have hAnonnegg : 0 ≤ Real.log (20:ℝ) := Real.log_nonneg (by norm_num)
  have hs3 := mul_le_mul h3 h3 h3nonneg (by norm_num : 0 ≤ (1098612289:ℝ)/1000000000)
  have hsA := mul_le_mul hA hA (by norm_num : 0 ≤ (2995732273:ℝ)/1000000000) hAnonnegg
  nlinarith only [hs3,hsA]

theorem band20 {n : ℕ} (hn : 20≤n) : (13:ℝ) < sharpBound n := by
  exact endpointTransfer (A:=20) (y:=13) (by decide) hn endpoint20

theorem endpoint70 : (29:ℝ)*(Real.log 3)^2 < 2*(Real.log (70:ℝ))^2 := by
  have h3 := log3Bounds.2
  have hA := log70Bounds.1
  have h3nonneg : 0 ≤ Real.log (3:ℝ) := Real.log_nonneg (by norm_num)
  have hAnonnegg : 0 ≤ Real.log (70:ℝ) := Real.log_nonneg (by norm_num)
  have hs3 := mul_le_mul h3 h3 h3nonneg (by norm_num : 0 ≤ (1098612289:ℝ)/1000000000)
  have hsA := mul_le_mul hA hA (by norm_num : 0 ≤ (4248495242:ℝ)/1000000000) hAnonnegg
  nlinarith only [hs3,hsA]

theorem band70 {n : ℕ} (hn : 70≤n) : (29:ℝ) < sharpBound n := by
  exact endpointTransfer (A:=70) (y:=29) (by decide) hn endpoint70

theorem endpoint714 : (71:ℝ)*(Real.log 3)^2 < 2*(Real.log (714:ℝ))^2 := by
  have h3 := log3Bounds.2
  have hA := log714Bounds.1
  have h3nonneg : 0 ≤ Real.log (3:ℝ) := Real.log_nonneg (by norm_num)
  have hAnonnegg : 0 ≤ Real.log (714:ℝ) := Real.log_nonneg (by norm_num)
  have hs3 := mul_le_mul h3 h3 h3nonneg (by norm_num : 0 ≤ (1098612289:ℝ)/1000000000)
  have hsA := mul_le_mul hA hA (by norm_num : 0 ≤ (6570882962:ℝ)/1000000000) hAnonnegg
  nlinarith only [hs3,hsA]

theorem band714 {n : ℕ} (hn : 714≤n) : (71:ℝ) < sharpBound n := by
  exact endpointTransfer (A:=714) (y:=71) (by decide) hn endpoint714

theorem endpoint22902 : (167:ℝ)*(Real.log 3)^2 < 2*(Real.log (22902:ℝ))^2 := by
  have h3 := log3Bounds.2
  have hA := log22902Bounds.1
  have h3nonneg : 0 ≤ Real.log (3:ℝ) := Real.log_nonneg (by norm_num)
  have hAnonnegg : 0 ≤ Real.log (22902:ℝ) := Real.log_nonneg (by norm_num)
  have hs3 := mul_le_mul h3 h3 h3nonneg (by norm_num : 0 ≤ (1098612289:ℝ)/1000000000)
  have hsA := mul_le_mul hA hA (by norm_num : 0 ≤ (10038979521:ℝ)/1000000000) hAnonnegg
  nlinarith only [hs3,hsA]

theorem band22902 {n : ℕ} (hn : 22902≤n) : (167:ℝ) < sharpBound n := by
  exact endpointTransfer (A:=22902) (y:=167) (by decide) hn endpoint22902

theorem pairEndpoint (a b u : ℝ) (hb : 0≤b) (h : 4*b≤a)
    (hu₁ : -1≤u) (hu₂ : u≤1) : a*(1-u)+2*b*(1-u^2) ≤ 2*a := by
  have ht := mul_le_mul_of_nonneg_left (show 1-u≤2 by linarith) (show 0≤2*b by linarith)
  have hfac : 0≤a-2*b*(1-u) := by linarith
  have hp := mul_nonneg (show 0≤1+u by linarith) hfac
  nlinarith only [hp]

theorem pairVertex (a b u : ℝ) (hb : 0<b) :
    a*(1-u)+2*b*(1-u^2) ≤ a+2*b+a^2/(8*b) := by
  have hp : 0≤(a+4*b*u)^2/(8*b) := div_nonneg (sq_nonneg _) (by positivity)
  have he : a+2*b+a^2/(8*b) - (a*(1-u)+2*b*(1-u^2)) =
      (a+4*b*u)^2/(8*b) := by
    field_simp [ne_of_gt hb]
    <;> ring
  linarith

theorem middleStarts :
    (16.11809565095832:ℝ) < Real.log (10000001:ℝ) := by
  linarith [log10000001Bounds.1]

theorem middleEnds : (58:ℝ) < 58.04575811833818 := by norm_num

theorem middleCellCover (L : ℝ) (hlo : 16.11809565095832≤L) (hhi : L≤58) :
    (16.11809565095832≤L ∧ L≤17.095055336743457) ∨
    (17.095055336743457≤L ∧ L≤18.3639593609273) ∨
    (18.3639593609273≤L ∧ L≤19.70783787010705) ∨
    (19.70783787010705≤L ∧ L≤21.47053685576734) ∨
    (21.47053685576734≤L ∧ L≤23.473546180345075) ∨
    (23.473546180345075≤L ∧ L≤26.021830899046545) ∨
    (26.021830899046545≤L ∧ L≤29.160643441257857) ∨
    (29.160643441257857≤L ∧ L≤32.98611183922858) ∨
    (32.98611183922858≤L ∧ L≤37.50999337381991) ∨
    (37.50999337381991≤L ∧ L≤43.15858408894152) ∨
    (43.15858408894152≤L ∧ L≤50.05375811833818) ∨
    (50.05375811833818≤L ∧ L≤58.04575811833818) := by
  by_cases h0 : L≤17.095055336743457
  · exact Or.inl ⟨by linarith,h0⟩
  · apply Or.inr
    by_cases h1 : L≤18.3639593609273
    · exact Or.inl ⟨by linarith,h1⟩
    · apply Or.inr
      by_cases h2 : L≤19.70783787010705
      · exact Or.inl ⟨by linarith,h2⟩
      · apply Or.inr
        by_cases h3 : L≤21.47053685576734
        · exact Or.inl ⟨by linarith,h3⟩
        · apply Or.inr
          by_cases h4 : L≤23.473546180345075
          · exact Or.inl ⟨by linarith,h4⟩
          · apply Or.inr
            by_cases h5 : L≤26.021830899046545
            · exact Or.inl ⟨by linarith,h5⟩
            · apply Or.inr
              by_cases h6 : L≤29.160643441257857
              · exact Or.inl ⟨by linarith,h6⟩
              · apply Or.inr
                by_cases h7 : L≤32.98611183922858
                · exact Or.inl ⟨by linarith,h7⟩
                · apply Or.inr
                  by_cases h8 : L≤37.50999337381991
                  · exact Or.inl ⟨by linarith,h8⟩
                  · apply Or.inr
                    by_cases h9 : L≤43.15858408894152
                    · exact Or.inl ⟨by linarith,h9⟩
                    · apply Or.inr
                      by_cases h10 : L≤50.05375811833818
                      · exact Or.inl ⟨by linarith,h10⟩
                      · apply Or.inr
                        exact ⟨by linarith,by linarith⟩

/-- The far-tail comparison needs no derivative monotonicity assumption.
For L≥100 put u=√(L/100)≥1; log u≤u−1 gives
log L≤u log 100, since log 100≥2. -/
theorem logRatios (L : ℝ) (hL : 100≤L) :
    Real.log L/L ≤ Real.log 100/100 ∧
    (Real.log L)^2/L ≤ (Real.log 100)^2/100 := by
  let u := Real.sqrt (L/100)
  have hu : 1≤u := by
    dsimp [u]
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith)
  have hu0 : 0<u := by linarith
  have hLu : L=100*u^2 := by
    dsimp [u]
    rw [Real.sq_sqrt (by linarith : 0≤L/100)]
    ring
  have hlog : Real.log L=Real.log 100+2*Real.log u := by
    rw [hLu,Real.log_mul (by norm_num) (by positivity),Real.log_pow]
    norm_num
  have hlogu := Real.log_le_sub_one_of_pos hu0
  have h100 : (2:ℝ)≤Real.log 100 := by linarith [log100Bounds.1]
  have hp := mul_nonneg (show 0≤u-1 by linarith) (show 0≤Real.log 100-2 by linarith)
  have hc : Real.log L≤Real.log 100*u := by nlinarith only [hlog,hlogu,hp]
  have hu2 : u≤u^2 := by nlinarith only [mul_nonneg (le_of_lt hu0) (show 0≤u-1 by linarith)]
  have hc2 := hc.trans (mul_le_mul_of_nonneg_left hu2 (show 0≤Real.log 100 by linarith))
  have hL0 : 0<L := by linarith
  have hln : 0≤Real.log L := Real.log_nonneg (by linarith)
  have hsq := mul_le_mul hc hc hln (by positivity : 0≤Real.log 100*u)
  constructor
  · apply (div_le_iff₀ hL0).2
    calc
      Real.log L ≤ Real.log 100*u^2 := hc2
      _ = Real.log 100/100*L := by rw [hLu]; ring
  · apply (div_le_iff₀ hL0).2
    calc
      (Real.log L)^2 ≤ (Real.log 100*u)^2 := by simpa [pow_two] using hsq
      _ = (Real.log 100)^2/100*L := by rw [hLu]; ring

theorem farTailRatio (L : ℝ) (hL : 100≤L) :
    (2*Real.log L+3+(31/50:ℝ)*(Real.log L)^2)/L ≤ 26/100 := by
  obtain ⟨h1,h2⟩ := logRatios L hL
  have h3 : (3:ℝ)/L ≤ 3/100 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hL
  have h100 := log100Bounds.2
  have hs := mul_le_mul h100 h100 (Real.log_nonneg (by norm_num)) (by norm_num : 0≤(4605170187:ℝ)/1000000000)
  rw [add_div,add_div,mul_div_assoc,mul_div_assoc]
  nlinarith only [h1,h2,h3,h100,hs]

theorem farTailStrict (L b : ℝ) (hL : 100≤L) (hb0 : 0≤b)
    (hb : b≤2*Real.log L+3+(31/50:ℝ)*(Real.log L)^2) :
    (L+b)^2 < sharpConstant*L^2 := by
  have hpos : 0<L := by linarith
  have h0 := (div_le_div_of_nonneg_right hb hpos.le).trans (farTailRatio L hL)
  have hb1 := (div_le_iff₀ hpos).1 h0
  have hsum : L+b≤(63/50:ℝ)*L := by linarith
  have hs := mul_le_mul hsum hsum (show 0≤L+b by linarith) (by positivity : 0≤(63/50:ℝ)*L)
  have h3 := log3Bounds.2
  have h3n := Real.log_nonneg (show (1:ℝ)≤3 by norm_num)
  have h3s := mul_le_mul h3 h3 h3n (by norm_num : 0≤(1098612289:ℝ)/1000000000)
  have hc : (63/50:ℝ)^2 < sharpConstant := by
    unfold sharpConstant
    apply (lt_div_iff₀ (sq_pos_of_pos (Real.log_pos (by norm_num)))).2
    nlinarith only [h3s]
  calc
    (L+b)^2 ≤ ((63/50:ℝ)*L)^2 := by simpa [pow_two] using hs
    _ = (63/50:ℝ)^2*L^2 := by ring
    _ < sharpConstant*L^2 := mul_lt_mul_of_pos_right hc (sq_pos_of_pos hpos)

#print axioms atanhSum
#print axioms atanhTail
#print axioms atanhEnclosure
#print axioms log2Precise
#print axioms log2Bounds
#print axioms log3Bounds
#print axioms log4Bounds
#print axioms log6Bounds
#print axioms log12Bounds
#print axioms log20Bounds
#print axioms log70Bounds
#print axioms log100Bounds
#print axioms log714Bounds
#print axioms log22902Bounds
#print axioms log10000001Bounds
#print axioms sharpConstant
#print axioms sharpBound
#print axioms sharpAtThree
#print axioms endpointTransfer
#print axioms endpoint4
#print axioms band4
#print axioms endpoint6
#print axioms band6
#print axioms endpoint12
#print axioms band12
#print axioms endpoint20
#print axioms band20
#print axioms endpoint70
#print axioms band70
#print axioms endpoint714
#print axioms band714
#print axioms endpoint22902
#print axioms band22902
#print axioms pairEndpoint
#print axioms pairVertex
#print axioms middleStarts
#print axioms middleEnds
#print axioms middleCellCover
#print axioms logRatios
#print axioms farTailRatio
#print axioms farTailStrict
end FM06.W09

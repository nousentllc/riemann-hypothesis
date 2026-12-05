import FinitePrecision

open Filter Topology
namespace FM06.LogInterval

theorem remainder_tendsto {t : ℚ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    Tendsto (fun m : ℕ => ((remainder t m : ℚ):ℝ)) atTop (𝓝 0) := by
  let x : ℝ := t
  have hx0 : 0 ≤ x := by dsimp [x]; exact_mod_cast ht0
  have hx1 : x < 1 := by dsimp [x]; exact_mod_cast ht1
  have hd : 0 < 1-x*x := by nlinarith [mul_pos (sub_pos.mpr hx1) (by linarith : 0 < 1+x)]
  have bound (m : ℕ) : (remainder t m : ℝ) ≤ (2*x^m)/(1-x*x) := by
    simp only [remainder, Rat.cast_div, Rat.cast_mul, Rat.cast_pow, Rat.cast_sub, Rat.cast_one,
      Rat.cast_ofNat, Rat.cast_add, Rat.cast_natCast]
    change 2*x^(2*m+1)/((2*(m:ℝ)+1)*(1-x*x)) ≤ (2*x^m)/(1-x*x)
    apply div_le_div₀ (by positivity) _ hd _
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hx0 hx1.le (show m ≤ 2*m+1 by omega)) (by norm_num)
    · nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) hd.le]
  apply squeeze_zero (fun m => by exact_mod_cast remainder_nonneg ht0 ht1 m) bound
  simpa using ((tendsto_const_nhds (x:=(2:ℝ))).mul (tendsto_pow_atTop_nhds_zero_of_lt_one hx0 hx1)).div_const (1-x*x)

theorem endpoints_tendsto {n k : ℕ} (hk : 2^k ≤ n) :
    Tendsto (fun m => ((endpoints n k m).1:ℝ)) atTop (𝓝 (Real.log n)) ∧
    Tendsto (fun m => ((endpoints n k m).2:ℝ)) atTop (𝓝 (Real.log n)) := by
  let t := parameter n (2^k)
  have hkq : (2:ℚ)^k ≤ n := by exact_mod_cast hk
  have hd : 0 < (n:ℚ)+2^k := by positivity
  have h0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hkq) hd.le
  have h1 : t < 1 := (div_lt_one hd).mpr (by linarith [show (0:ℚ)<2^k by positivity])
  have width (m : ℕ) :
      ((endpoints n k m).2:ℝ)-((endpoints n k m).1:ℝ) =
        k*(remainder (1/3) m : ℝ)+(remainder t m : ℝ) := by
    simp only [endpoints, upper, t, Rat.cast_add, Rat.cast_mul, Rat.cast_natCast]
    ring
  have delta : Tendsto (fun m => ((endpoints n k m).2:ℝ)-((endpoints n k m).1:ℝ)) atTop (𝓝 0) := by
    simp only [width]
    simpa using ((tendsto_const_nhds (x:=(k:ℝ))).mul
      (remainder_tendsto (t:=1/3) (by norm_num) (by norm_num))).add (remainder_tendsto h0 h1)
  have dl : Tendsto (fun m => Real.log n-((endpoints n k m).1:ℝ)) atTop (𝓝 0) :=
    squeeze_zero (fun m => sub_nonneg.mpr (endpoints_spec hk m).2.1)
      (fun m => sub_le_sub_right (endpoints_spec hk m).2.2 _) delta
  have lo := (tendsto_const_nhds (x:=Real.log n)).sub dl
  have lo' : Tendsto (fun m => ((endpoints n k m).1:ℝ)) atTop (𝓝 (Real.log n)) := by
    simpa using lo
  refine ⟨lo',?_⟩
  simpa using delta.add lo'

/-- Interior-to-floor completeness for unlimited precision. This theorem assumes a strict
    lower-bound gap at the given input and imposes no uniform precision cutoff. -/
theorem eventually_resolves {n k : ℕ} (hk : 2^k ≤ n)
    (hgap : (Nat.floor (2*Real.log n^2):ℝ) < 2*Real.log n^2) :
    ∀ᶠ m in atTop, runCandidate n k m = some (Nat.floor (2*Real.log n^2)) := by
  let x := 2*Real.log n^2
  let B := Nat.floor x
  obtain ⟨hl,hu⟩ := endpoints_tendsto hk
  have left := (tendsto_const_nhds (x:=(2:ℝ))).mul (hl.pow 2)
  have right := (tendsto_const_nhds (x:=(2:ℝ))).mul (hu.pow 2)
  have below : ∀ᶠ m : ℕ in atTop, (B:ℝ) < 2*((endpoints n k m).1:ℝ)^2 :=
    left.eventually_const_lt hgap
  have above : ∀ᶠ m : ℕ in atTop, 2*((endpoints n k m).2:ℝ)^2 < (B:ℝ)+1 :=
    right.eventually_lt_const (Nat.lt_floor_add_one x)
  filter_upwards [below,above] with m hlow hupp
  have hpair := endpoints_spec hk m
  have hpos : 0 ≤ ((endpoints n k m).1:ℝ) := by exact_mod_cast hpair.1
  have order := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hpos (hpair.2.1.trans hpair.2.2) 2) (by norm_num : (0:ℝ)≤2)
  have floor_of {v : ℚ} (b : (B:ℝ)<2*(v:ℝ)^2) (u : 2*(v:ℝ)^2<(B:ℝ)+1) :
      Nat.floor (2*v^2) = B := by
    apply (Nat.floor_eq_iff (by positivity)).mpr
    exact ⟨by exact_mod_cast b.le, by exact_mod_cast u⟩
  rw [runCandidate_eq]
  simp only [candidate, floor_of hlow (order.trans_lt hupp), floor_of (hlow.trans_le order) hupp, ite_true]
  rfl

#print axioms remainder_tendsto
#print axioms endpoints_tendsto
#print axioms eventually_resolves

end FM06.LogInterval

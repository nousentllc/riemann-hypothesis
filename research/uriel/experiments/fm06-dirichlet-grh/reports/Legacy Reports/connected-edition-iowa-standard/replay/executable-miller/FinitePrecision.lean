import AdapterClosure

namespace FM06.LogInterval

lemma lower_nonneg {t : ℚ} (ht : 0 ≤ t) (m : ℕ) : 0 ≤ lower t m :=
  Finset.sum_nonneg (fun _ _ => show 0 ≤ term t _ by unfold term; positivity)

lemma remainder_nonneg {t : ℚ} (h0 : 0 ≤ t) (h1 : t < 1) (m : ℕ) : 0 ≤ remainder t m := by
  unfold remainder
  apply div_nonneg (by positivity) (mul_nonneg (by positivity) _)
  nlinarith [mul_nonneg (sub_nonneg.mpr h1.le) (add_nonneg h0 zero_le_one)]

lemma remainder_third (m : ℕ) :
    remainder (1/3) m = 3 / (4*(2*(m:ℚ)+1)*9^m) := by
  unfold remainder
  rw [pow_add, pow_mul]
  norm_num
  field_simp
  ring_nf
  rw [← mul_pow]
  norm_num

lemma lower_third (m : ℕ) (hm : 1 ≤ m) : (2:ℚ)/3 ≤ lower (1/3) m := by
  cases m with
  | zero => omega
  | succ m =>
    have h := Finset.single_le_sum (f:=term (1/3))
      (fun i _ => show 0 ≤ term (1/3) i by unfold term; positivity)
      (Finset.mem_range.mpr (Nat.zero_lt_succ m))
    have hz : term (1/3) 0 = 2/3 := by norm_num [term]
    rw [hz] at h
    exact h

/-- The part of the squared endpoint width coming from the repeated ln 2 enclosure. -/
def widthCoeff (m : ℕ) : ℚ := 2 * (upper (1/3) m ^ 2 - lower (1/3) m ^ 2)

theorem endpoint_width {n k : ℕ} (hk : 2^k ≤ n) (m : ℕ) :
    (k:ℚ)^2 * widthCoeff m ≤
      2*(endpoints n k m).2^2 - 2*(endpoints n k m).1^2 := by
  let t := parameter n (2^k)
  have hkq : (2:ℚ)^k ≤ n := by exact_mod_cast hk
  have hden : 0 < (n:ℚ)+2^k := by positivity
  have h0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hkq) hden.le
  have h1 : t < 1 := (div_lt_one hden).mpr (by linarith [show (0:ℚ)<2^k by positivity])
  have l0 := lower_nonneg (t:=1/3) (by norm_num) m
  have e0 := remainder_nonneg (t:=1/3) (by norm_num) (by norm_num) m
  have a := lower_nonneg h0 m
  have b := remainder_nonneg h0 h1 m
  change (k:ℚ)^2 * widthCoeff m ≤ 2*(k*upper (1/3) m+upper t m)^2-2*(k*lower (1/3) m+lower t m)^2
  unfold widthCoeff upper
  rw [← sub_nonneg]
  ring_nf
  positivity

lemma floor_strict_of_unit_width {a b : ℚ} (ha : 0 ≤ a) (hab : 1 ≤ b-a) :
    Nat.floor a < Nat.floor b := by
  apply Nat.lt_of_succ_le
  apply Nat.le_floor
  push_cast
  linarith [Nat.floor_le ha]

theorem fails_of_width {n k m : ℕ} (hk : 2^k ≤ n) (hw : 1 ≤ (k:ℚ)^2 * widthCoeff m) :
    runCandidate n k m = none := by
  have h := floor_strict_of_unit_width (a:=2*(endpoints n k m).1^2) (by positivity)
    (hw.trans (endpoint_width hk m))
  rw [runCandidate_eq]
  simp [candidate, h.ne]

theorem coeff_bound (m : ℕ) (hm : 1 ≤ m) :
    2 / ((2*(m:ℚ)+1)*9^m) ≤ widthCoeff m := by
  have hl := lower_third m hm
  have he := remainder_nonneg (t:=1/3) (by norm_num) (by norm_num) m
  have hmul := mul_le_mul_of_nonneg_right hl he
  have heq : (8:ℚ)/3 * remainder (1/3) m = 2 / ((2*(m:ℚ)+1)*9^m) := by
    rw [remainder_third]
    field_simp
    ring
  unfold widthCoeff upper
  rw [← heq]
  nlinarith [sq_nonneg (remainder (1/3) m)]

/-- Uniform sufficient threshold for the fixed eight-attempt exact-mode routine. -/
theorem default_width {k m : ℕ} (hk : 33*3^1024 ≤ k) (hm : 1 ≤ m) (hM : m ≤ 1024) :
    1 ≤ (k:ℚ)^2 * widthCoeff m := by
  have hcast : (33:ℚ)*3^(1024:ℕ) ≤ k := by exact_mod_cast hk
  have base : (2*(m:ℚ)+1)*9^m ≤ 2049*(9:ℚ)^(1024:ℕ) := by
    apply mul_le_mul _ (pow_le_pow_right₀ (by norm_num) hM) (by positivity) (by norm_num)
    exact_mod_cast (by omega : 2*m+1 ≤ 2049)
  have sqk := pow_le_pow_left₀ (by positivity) hcast 2
  have power (j : ℕ) : ((3:ℚ)^j)^2 = 9^j := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  rw [mul_pow, power] at sqk
  have hnum : (2049:ℚ)*9^(1024:ℕ) ≤ (k:ℚ)^2 * 2 := by
    calc
      (2049:ℚ)*9^(1024:ℕ) ≤ (33^2*2)*9^(1024:ℕ) :=
        mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = (33^2*9^(1024:ℕ))*2 := mul_right_comm _ _ _
      _ ≤ (k:ℚ)^2*2 := mul_le_mul_of_nonneg_right sqk (by norm_num)
  have low : 1 ≤ (k:ℚ)^2 * (2/((2*(m:ℚ)+1)*9^m)) := by
    rw [← mul_div_assoc, le_div_iff₀ (by positivity), one_mul]
    exact base.trans hnum
  exact low.trans (mul_le_mul_of_nonneg_left (coeff_bound m hm) (sq_nonneg _))

theorem fixed_schedule_unresolved {n k : ℕ} (hk : 33*3^1024 ≤ k) (hn : 2^k ≤ n) :
    search n k defaultTerms = none := by
  have go (ms : List ℕ) (hm : ∀ m ∈ ms, 1 ≤ m ∧ m ≤ 1024) : search n k ms = none := by
    induction ms with
    | nil => rfl
    | cons a as ih =>
      have h := hm a (by simp)
      rw [search, fails_of_width hn (default_width hk h.1 h.2)]
      exact ih (fun x hx => hm x (by simp [hx]))
  apply go
  intro m h
  simp [defaultTerms] at h
  omega

theorem exactMode_unresolved {n : ℕ} (ho : Odd n) (hn : 2 < n)
    (hk : 33*3^1024 ≤ Nat.log 2 n) : exactMode n = none := by
  have h := fixed_schedule_unresolved hk (Nat.pow_log_le_self 2 (by omega : n ≠ 0))
  rw [Nat.odd_iff] at ho
  simp [exactMode, h, show ¬ n < 2 by omega, show n ≠ 2 by omega, ho]

/-- The already-supported conservative mode is total at every input. -/
def conservativeMode (n : ℕ) : Bool :=
  FM06.SquareLoop.withBound n ((if n = 0 then 0 else Nat.log 2 n + 1)^2)

theorem conservativeMode_iff_prime (h : Miller.BachSubgroupBound 2) (n : ℕ) :
    conservativeMode n = true ↔ n.Prime := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [conservativeMode, FM06.SquareLoop.withBound, Nat.not_prime_zero]
  · unfold conservativeMode
    split_ifs with hz
    · omega
    · exact FM06.SquareLoop.withBound_iff_prime h n _ (Nat.floor_le_of_le (Miller.two_mul_log_sq_le_millerBound n))

#print axioms conservativeMode_iff_prime
#print axioms endpoint_width
#print axioms fixed_schedule_unresolved
#print axioms exactMode_unresolved

end FM06.LogInterval

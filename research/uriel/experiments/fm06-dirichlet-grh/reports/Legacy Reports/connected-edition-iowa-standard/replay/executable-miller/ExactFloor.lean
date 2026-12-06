import LogInterval
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Nat.Log

namespace FM06.LogInterval

def parameter (a b : ℚ) : ℚ := (a-b)/(a+b)
def upper (t : ℚ) (m : ℕ) : ℚ := lower t m + remainder t m
def endpoints (n k m : ℕ) : ℚ × ℚ :=
  let t := parameter n (2^k)
  (k * lower (1/3) m + lower t m, k * upper (1/3) m + upper t m)

theorem ratio_bounds {a b : ℚ} (hb : 0 < b) (hba : b ≤ a) (m : ℕ) :
    (lower (parameter a b) m : ℝ) ≤ Real.log ((a:ℝ)/b) ∧
    Real.log ((a:ℝ)/b) ≤ (upper (parameter a b) m : ℝ) := by
  have hab : 0 < a+b := by linarith
  have h0 : 0 ≤ parameter a b := div_nonneg (sub_nonneg.mpr hba) hab.le
  have h1 : parameter a b < 1 := (div_lt_one hab).mpr (by linarith)
  have h := enclosure h0 h1 m
  have t0 : (0:ℝ) ≤ (parameter a b : ℚ) := by exact_mod_cast h0
  have t1 : ((parameter a b : ℚ):ℝ) < 1 := by exact_mod_cast h1
  have hratio : (1 + ((parameter a b : ℚ):ℝ)) / (1 - ((parameter a b : ℚ):ℝ)) = (a:ℝ)/b := by
    have bp : (0:ℝ)<b := by exact_mod_cast hb
    have abp : (0:ℝ)<(a:ℝ)+b := by exact_mod_cast hab
    have denom : 1 - ((parameter a b : ℚ):ℝ) ≠ 0 := by linarith
    apply (div_eq_iff denom).mpr
    simp only [parameter, Rat.cast_div, Rat.cast_sub, Rat.cast_add]
    field_simp
    ring
  rw [← Real.log_div (by linarith : 1 + ((parameter a b : ℚ):ℝ) ≠ 0)
         (by linarith : 1 - ((parameter a b : ℚ):ℝ) ≠ 0), hratio] at h
  exact h

theorem endpoints_spec {n k : ℕ} (hk : 2^k ≤ n) (m : ℕ) :
    0 ≤ (endpoints n k m).1 ∧
    ((endpoints n k m).1 : ℝ) ≤ Real.log n ∧ Real.log n ≤ ((endpoints n k m).2 : ℝ) := by
  have powpos : (0:ℚ)<2^k := by positivity
  have hkq : (2:ℚ)^k ≤ n := by exact_mod_cast hk
  have ha := ratio_bounds powpos hkq m
  have hb := ratio_bounds (a:=2) (b:=1) (by norm_num) (by norm_num) m
  norm_num [parameter] at hb
  have hnpos : 0 < n := lt_of_lt_of_le (by positivity) hk
  have hnr : (0:ℝ)<n := by exact_mod_cast hnpos
  have eqlog : Real.log ((n:ℝ)/(2:ℝ)^k) = Real.log n - k * Real.log 2 := by
    rw [Real.log_div hnr.ne' (by positivity), Real.log_pow]
  push_cast at ha
  rw [eqlog] at ha
  have hlo {t : ℚ} (ht : 0 ≤ t) : 0 ≤ lower t m := by
    exact Finset.sum_nonneg (fun j _ => show 0 ≤ term t j by unfold term; positivity)
  have hp : 0 ≤ parameter n (2^k) := by
    exact div_nonneg (sub_nonneg.mpr hkq) (by positivity)
  constructor
  · unfold endpoints
    exact add_nonneg (mul_nonneg (by positivity) (hlo (by norm_num))) (hlo hp)
  · simp only [endpoints, Rat.cast_add, Rat.cast_mul, Rat.cast_natCast]
    constructor
    · linarith [mul_le_mul_of_nonneg_left hb.1 (Nat.cast_nonneg (α:=ℝ) k)]
    · linarith [mul_le_mul_of_nonneg_left hb.2 (Nat.cast_nonneg (α:=ℝ) k)]

/-- The actual floor certificate checks the two rational floors for equality. -/
def candidate (n k m : ℕ) : Option ℕ :=
  let e := endpoints n k m
  let l := Nat.floor (2*e.1^2)
  let u := Nat.floor (2*e.2^2)
  if l = u then some l else none

theorem candidate_sound {n k m B : ℕ} (hk : 2^k ≤ n) (accept : candidate n k m = some B) :
    B = Nat.floor (2 * Real.log n ^ 2) := by
  let e := endpoints n k m
  obtain ⟨h0,hlo,hhi⟩ := endpoints_spec hk m
  have e0 : (0:ℝ) ≤ (e.1:ℝ) := by change 0 ≤ ((endpoints n k m).1:ℝ); exact_mod_cast h0
  have hl : (e.1:ℝ) ≤ Real.log n := hlo
  have hu : Real.log n ≤ (e.2:ℝ) := hhi
  have casts (v : ℚ) : Nat.floor (2 * (v:ℝ)^2) = Nat.floor (2*v^2) := by
    rw [← Int.floor_toNat, ← Int.floor_toNat (2*v^2)]
    have cast : (2:ℝ)*(v:ℝ)^2 = ((2*v^2:ℚ):ℝ) := by norm_cast
    rw [cast, Rat.floor_cast]
  have bl := Nat.floor_mono (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ e0 hl 2) (by norm_num : (0:ℝ)≤2))
  have bu := Nat.floor_mono (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (e0.trans hl) hu 2) (by norm_num : (0:ℝ)≤2))
  rw [casts] at bl bu
  change (if Nat.floor (2*e.1^2) = Nat.floor (2*e.2^2) then some (Nat.floor (2*e.1^2)) else none) = some B at accept
  split at accept
  · simp only [Option.some.injEq] at accept
    omega
  · contradiction

#print axioms endpoints_spec
#print axioms candidate_sound

end FM06.LogInterval

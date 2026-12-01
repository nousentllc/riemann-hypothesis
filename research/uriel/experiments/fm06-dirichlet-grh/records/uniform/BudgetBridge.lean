import CapBridge
namespace W03Uniform
open LLS.Check W03Analytic

theorem bq_move (d : BD) (lo hi : Rat) (hk : 0 ≤ k2 d.x d.s1 d.s2 d.l2) (hb : hi ≤ d.Lb) :
    Bq d ≤ Bq (endpoints d lo hi) := by
  have e : Bq (endpoints d lo hi) = Bq d + k2 d.x d.s1 d.s2 d.l2 * (d.Lb-hi) := by
    unfold Bq endpoints
    dsimp only
    ring
  rw [e]
  exact le_add_of_nonneg_right (mul_nonneg hk (sub_nonneg.mpr hb))

theorem floor_budget {z : Rat} {k : Nat} (h : ((k+1 : Nat) : Rat) ≤ z * (SC : Rat)) :
    k < (z * (SC : Rat)).floor.toNat ∧
    (((z * (SC : Rat)).floor.toNat : Nat) : Rat) / (SC : Rat) ≤ z := by
  let j := (z * (SC : Rat)).floor
  have hj : (k+1 : Int) ≤ j := Rat.le_floor_iff.mpr (by exact_mod_cast h)
  have hnon : 0 ≤ j := by omega
  have hi : ((j.toNat : Nat) : Int) = j := Int.toNat_of_nonneg hnon
  constructor
  · change k < j.toNat
    omega
  · change (j.toNat : Rat) / (SC : Rat) ≤ z
    apply (div_le_iff₀ (by norm_num [SC] : (0 : Rat) < SC)).mpr
    have hh : (j.toNat : Rat) = (j : Rat) := by exact_mod_cast hi
    rw [hh]
    exact Rat.floor_le _

theorem via_cap {a b t cap : Nat} {lo hi : Rat} (anchor : BD)
    (hd : mkBD 1024 a b = endpoints anchor lo hi)
    (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 2^27)
    (hla : 0 ≤ lo) (hxa : (anchor.x : Rat) ≤ 2*lo*lo) (h64 : ¬ anchor.x < 64)
    (hside : sideOK anchor = true) (hhi : 0 ≤ hi) (hord : hi ≤ anchor.Lb)
    (hnp : anchor.x < NP) (hw : wListOK anchor = true)
    (hk : 0 ≤ k2 anchor.x anchor.s1 anchor.s2 anchor.l2)
    (hex : 8*t + excess anchor t ≤ cap) (hcap : ((cap+1 : Nat) : Rat) ≤ Bq anchor * (SC : Rat)) :
    blockOK 1024 a b = true := by
  let d := endpoints anchor lo hi
  have hz : ((cap+1 : Nat) : Rat) ≤ Bq d * (SC : Rat) :=
    hcap.trans (mul_le_mul_of_nonneg_right (bq_move anchor lo hi hk hord) (by positivity))
  obtain ⟨hbn,hfloor⟩ := floor_budget hz
  apply via_divisors a b d _ (wList d) hd hla hxa h64 (move_side anchor lo hi hside hhi) hnp hw rfl hfloor rfl
  apply allQ_of_range
  intro q hqa hqb
  apply decide_eq_true
  have hq : q < 2^27 := by omega
  exact ((divisor_bound d t (by omega) hq).trans hex).trans_lt hbn
end W03Uniform

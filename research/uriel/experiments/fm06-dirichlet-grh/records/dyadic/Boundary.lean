import Dyadic
import LLS.Bach2.Sound

namespace FM06.Dyadic
open LLS.Check

def static (d : BD) : Bool :=
  let bh := betHi d.x d.s1 d.s2 d.l2 (logLo P0 MP) P0
  decide (0 < logLo P0 MP) && decide (bh ≤ k1 d.x d.s1 d.s2 d.l1) &&
    ps.all (fun p => peOK d (mkPE p))

def margin (d : BD) : Rat :=
  let bl := betLo d.x d.s1 d.s2 d.l1 (logHi P0 MP) P0
  let bh := betHi d.x d.s1 d.s2 d.l2 (logLo P0 MP) P0
  Bq d - bh*d.Lb - (ps.map fun p => pos (wOf d (mkPE p) - bl*(mkPE p).lo)).sum

def slope (d : BD) : Rat :=
  k2 d.x d.s1 d.s2 d.l2 + betHi d.x d.s1 d.s2 d.l2 (logLo P0 MP) P0

theorem shift (i j t : Nat) : margin (point i j) = margin (point i t) +
    slope (point i 0) * (high t - high j) := by
  let d := point i 0
  change margin {d with Lb := high j} = margin {d with Lb := high t} + slope d * _
  unfold margin slope Bq wOf
  dsimp only
  ring

theorem high_mono {a b : Nat} (h : a ≤ b) : high a ≤ high b := by
  unfold high
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right (Nat.mul_le_mul_right 64 h) 1)
      (by decide)) (by decide +kernel)
theorem high_pos (j : Nat) : 0 ≤ high j := by
  unfold high
  exact mul_nonneg (div_nonneg (by positivity) (by decide)) (by decide +kernel)

-- The endpoint changes only Lb. Every other condition is checked once at the anchor.
def fixed (i : Nat) : Bool :=
  let d := point i 0
  decide (0 ≤ d.La) && decide ((d.x : Rat) ≤ 2*d.La*d.La) && decide (NP ≤ d.x) &&
  decide (64 ≤ d.x) && sideOK d && static d && decide (0 ≤ slope d)

theorem boundary {i t : Nat} (hf : fixed i = true)
    (hp : 0 < margin (point i t)) (hn : margin (point i (t+1)) ≤ 0) (j : Nat) :
    blockOK 64 (2^i) (2^j) = true ↔ j ≤ t := by
  simp only [fixed, Bool.and_eq_true, decide_eq_true_eq] at hf
  obtain ⟨⟨⟨⟨⟨⟨ha,hx⟩,hnp⟩,h64⟩,hs⟩,hstatic⟩,hslope⟩ := hf
  have hs' : sideOK (point i j) = true := by
    unfold sideOK at hs ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hs ⊢
    exact ⟨⟨hs.1.1,high_pos j⟩,hs.2⟩
  have he : blockOK 64 (2^i) (2^j) = true ↔ 0 < margin (point i j) := by
    unfold blockOK
    simp only [point_eq, test_eq]
    have n64 : ¬ (point i j).x < 64 := Nat.not_lt.mpr h64
    have nnp : ¬ (point i j).x < NP := Nat.not_lt.mpr hnp
    have htest : test (point i j) = (static (point i 0) && decide (0 < margin (point i j))) := rfl
    have ha' : 0 ≤ (point i j).La := ha
    have hx' : ((point i j).x : Rat) ≤ 2*(point i j).La*(point i j).La := hx
    simp only [ha', hx', n64, nnp, hs', htest, hstatic, decide_true, decide_false,
      ite_false, Bool.true_and, Bool.false_and, Bool.or_false, decide_eq_true_eq]
  rw [he]
  constructor
  · intro hj
    by_contra! h
    have hbad := high_mono (show t+1 ≤ j from h)
    rw [shift i j (t+1)] at hj
    exact (not_lt_of_ge (add_nonpos hn (mul_nonpos_of_nonneg_of_nonpos hslope (sub_nonpos.mpr hbad)))) hj
  · intro hj
    rw [shift i j t]
    exact add_pos_of_pos_of_nonneg hp (mul_nonneg hslope (sub_nonneg.mpr (high_mono hj)))

end FM06.Dyadic

import LLS.Bach2.Sound
import UniformTools

namespace W03Uniform
open LLS.Check
def endpoints (d : BD) (lo hi : Rat) : BD := {d with La := lo, Lb := hi}
def slope (d : BD) : Rat :=
  k2 d.x d.s1 d.s2 d.l2 + betHi d.x d.s1 d.s2 d.l2 (logLo P0 MP) P0
def margin (d : BD) : Rat :=
  let bl := betLo d.x d.s1 d.s2 d.l1 (logHi P0 MP) P0
  let bh := betHi d.x d.s1 d.s2 d.l2 (logLo P0 MP) P0
  Bq d - bh*d.Lb - ((primesL.filter (· < P0)).map fun p => pos (wOf d (mkPE p) - bl*(mkPE p).lo)).sum

theorem margin_shift (d : BD) (lo hi : Rat) :
    margin (endpoints d lo hi) = margin d + slope d * (d.Lb-hi) := by
  unfold margin endpoints Bq slope
  dsimp only
  unfold wOf
  dsimp only
  ring

theorem move_uniform (d : BD) (lo hi : Rat) (h : unifOK d = true)
    (hs : 0 ≤ slope d) (hl : hi ≤ d.Lb) : unifOK (endpoints d lo hi) = true := by
  unfold unifOK at h ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  refine ⟨h.1, ?_⟩
  change 0 < margin (endpoints d lo hi)
  rw [margin_shift]
  exact add_pos_of_pos_of_nonneg h.2 (mul_nonneg hs (sub_nonneg.mpr hl))

theorem move_side (d : BD) (lo hi : Rat) (h : sideOK d = true) (hl : 0 ≤ hi) :
    sideOK (endpoints d lo hi) = true := by
  unfold sideOK at h ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  exact ⟨⟨h.1.1, hl⟩, h.2⟩
end W03Uniform

namespace W03Uniform
open LLS.Check

def coreData (x : Nat) : BD :=
  let r := Nat.sqrt (x * 4^20)
  let l1 := logLo x MP
  ⟨x, (r : Rat)/(2^20 : Nat), ((r+1 : Nat) : Rat)/(2^20 : Nat),
    l1, logHi x MP, 0, 0, if x < NP then cesLo x else l1-2⟩

theorem mkBD_endpoints {m a b x : Nat} {lo hi : Rat}
    (ha : logLo a m = lo) (hb : logHi b m = hi)
    (hx : (2*lo*lo).floor.toNat = x) :
    mkBD m a b = endpoints (coreData x) lo hi := by
  unfold mkBD
  simp only [ha, hx, hb]
  rfl

theorem lo_bits {p m k : Nat} {r : Rat} (h : (p^m).log2 = k)
    (hr : (k : Rat)/(m : Rat)*lg2lo = r) : logLo p m = r := by
  unfold logLo
  rw [h]
  exact hr

theorem hi_bits {p m k : Nat} {r : Rat} (h : (p^m).log2 = k)
    (hr : ((k+1 : Nat) : Rat)/(m : Rat)*lg2hi = r) : logHi p m = r := by
  unfold logHi
  rw [h]
  exact hr
end W03Uniform

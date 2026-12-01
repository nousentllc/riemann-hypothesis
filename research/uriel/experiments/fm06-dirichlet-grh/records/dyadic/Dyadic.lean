import UniformTools
namespace FM06.Dyadic
open LLS.Check
def low (i : Nat) : Rat := ((i*64 : Nat) : Rat)/64*lg2lo
def high (i : Nat) : Rat := ((i*64+1 : Nat) : Rat)/64*lg2hi

theorem lo_eq (i : Nat) : logLo (2^i) 64 = low i := by
  unfold logLo low
  rw [← Nat.pow_mul, Nat.log2_two_pow]
  rfl
theorem hi_eq (i : Nat) : logHi (2^i) 64 = high i := by
  unfold logHi high
  rw [← Nat.pow_mul, Nat.log2_two_pow]
  rfl

def point (i j : Nat) : BD :=
  let a := low i
  let x := (2*a*a).floor.toNat
  let r := Nat.sqrt (x*4^20)
  let l := logLo x MP
  ⟨x, (r : Rat)/(2^20 : Nat), ((r+1 : Nat) : Rat)/(2^20 : Nat), l, logHi x MP,
    a, high j, if x < NP then cesLo x else l-2⟩
theorem point_eq (i j : Nat) : mkBD 64 (2^i) (2^j) = point i j := by
  unfold mkBD point
  rw [lo_eq, hi_eq]

def ps : List Nat := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47]
def test (d : BD) : Bool :=
  let lP := logLo P0 MP
  let hP := logHi P0 MP
  let bl := betLo d.x d.s1 d.s2 d.l1 hP (P0 : Rat)
  let bh := betHi d.x d.s1 d.s2 d.l2 lP (P0 : Rat)
  decide (0 < lP) && decide (bh ≤ k1 d.x d.s1 d.s2 d.l1) && ps.all (fun p => peOK d (mkPE p)) &&
  decide (0 < Bq d - bh*d.Lb - (ps.map fun p => pos (wOf d (mkPE p) - bl*(mkPE p).lo)).sum)
theorem test_eq (d : BD) : unifOK d = test d := by
  unfold unifOK test
  rw [W03Uniform.small_primes]
  rfl
def checked (i j : Nat) : Bool :=
  let d := point i j
  decide (0 ≤ d.La) && decide ((d.x : Rat) ≤ 2*d.La*d.La) && decide (64 ≤ d.x) &&
  sideOK d && test d
theorem block {i j : Nat} (h : checked i j = true) : blockOK 64 (2^i) (2^j) = true := by
  simp only [checked, Bool.and_eq_true, decide_eq_true_eq] at h
  exact W03Uniform.via_uniform (point_eq i j) h.1.1.1.1 h.1.1.1.2 (Nat.not_lt.mpr h.1.1.2) h.1.2
    ((test_eq _).trans h.2)

end FM06.Dyadic

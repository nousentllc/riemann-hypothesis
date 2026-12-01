import Dyadic
namespace FM06.Dyadic
open LLS.Check

def lowerBit (e : Nat) : Rat := (e : Rat)/(MP : Rat)*lg2lo
def upperBit (e : Nat) : Rat := ((e+1 : Nat) : Rat)/(MP : Rat)*lg2hi
def witness (i j x e : Nat) : BD :=
  let r := Nat.sqrt (x*4^20)
  ⟨x, (r : Rat)/(2^20 : Nat), ((r+1 : Nat) : Rat)/(2^20 : Nat), lowerBit e, upperBit e,
    low i, high j, lowerBit e-2⟩
theorem point_witness {i x e : Nat}
    (hx : (2*low i*low i).floor.toNat = x) (hn : ¬x < NP)
    (h : (x^MP).log2 = e) (j : Nat) : point i j = witness i j x e := by
  unfold point witness
  simp only [hx, hn, if_false, logLo, logHi, h, lowerBit, upperBit]
theorem certify_bit {n e : Nat} (nz : n^MP ≠ 0) (lo : 2^e ≤ n^MP) (hi : n^MP < 2^(e+1)) :
    (n^MP).log2 = e := (Nat.log2_eq_iff nz).2 ⟨lo,hi⟩
end FM06.Dyadic

import Data
import Boundary
namespace FM06.Dyadic
open LLS.Check
set_option maxRecDepth 60000
theorem bit2 : (2^MP : Nat).log2 = 1024 := certify_bit (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem bit3 : (3^MP : Nat).log2 = 1623 := certify_bit (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem bit5 : (5^MP : Nat).log2 = 2377 := certify_bit (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem bit7 : (7^MP : Nat).log2 = 2874 := certify_bit (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem bit11 : (11^MP : Nat).log2 = 3542 := certify_bit (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem bit13 : (13^MP : Nat).log2 = 3789 := certify_bit (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem bit17 : (17^MP : Nat).log2 = 4185 := certify_bit (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem bit19 : (19^MP : Nat).log2 = 4349 := certify_bit (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem bit23 : (23^MP : Nat).log2 = 4632 := certify_bit (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem bit29 : (29^MP : Nat).log2 = 4974 := certify_bit (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem bit31 : (31^MP : Nat).log2 = 5073 := certify_bit (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem bit37 : (37^MP : Nat).log2 = 5334 := certify_bit (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem bit41 : (41^MP : Nat).log2 = 5486 := certify_bit (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem bit43 : (43^MP : Nat).log2 = 5556 := certify_bit (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem bit47 : (47^MP : Nat).log2 = 5687 := certify_bit (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem bit53 : (53^MP : Nat).log2 = 5865 := certify_bit (by decide +kernel) (by decide +kernel) (by decide +kernel)
def entries : List PE := [⟨2, lowerBit 1024, upperBit 1024⟩, ⟨3, lowerBit 1623, upperBit 1623⟩, ⟨5, lowerBit 2377, upperBit 2377⟩, ⟨7, lowerBit 2874, upperBit 2874⟩, ⟨11, lowerBit 3542, upperBit 3542⟩, ⟨13, lowerBit 3789, upperBit 3789⟩, ⟨17, lowerBit 4185, upperBit 4185⟩, ⟨19, lowerBit 4349, upperBit 4349⟩, ⟨23, lowerBit 4632, upperBit 4632⟩, ⟨29, lowerBit 4974, upperBit 4974⟩, ⟨31, lowerBit 5073, upperBit 5073⟩, ⟨37, lowerBit 5334, upperBit 5334⟩, ⟨41, lowerBit 5486, upperBit 5486⟩, ⟨43, lowerBit 5556, upperBit 5556⟩, ⟨47, lowerBit 5687, upperBit 5687⟩]
theorem entries_ok : ps.map mkPE = entries := by
  simp only [ps, entries, List.map_cons, List.map_nil, mkPE, logLo, logHi, lowerBit, upperBit, bit2, bit3, bit5, bit7, bit11, bit13, bit17, bit19, bit23, bit29, bit31, bit37, bit41, bit43, bit47]
def l53 := lowerBit 5865
def h53 := upperBit 5865
theorem l53_ok : logLo P0 MP = l53 := by unfold logLo P0 l53 lowerBit; rw [bit53]
theorem h53_ok : logHi P0 MP = h53 := by unfold logHi P0 h53 upperBit; rw [bit53]

def staticTab (d : BD) : Bool :=
  decide (0 < l53) && decide (betHi d.x d.s1 d.s2 d.l2 l53 P0 ≤ k1 d.x d.s1 d.s2 d.l1) &&
  entries.all (peOK d)
theorem static_tab (d : BD) : static d = staticTab d := by
  unfold static staticTab
  rw [← entries_ok, List.all_map, l53_ok]
  rfl

def marginTab (d : BD) : Rat :=
  let bl := betLo d.x d.s1 d.s2 d.l1 h53 P0
  Bq d - betHi d.x d.s1 d.s2 d.l2 l53 P0*d.Lb -
    (entries.map fun e => pos (wOf d e - bl*e.lo)).sum
theorem margin_tab (d : BD) : margin d = marginTab d := by
  unfold margin marginTab
  simp only [← entries_ok, List.map_map, l53_ok, h53_ok]
  rfl

theorem slope_tab (d : BD) : slope d =
    k2 d.x d.s1 d.s2 d.l2 + betHi d.x d.s1 d.s2 d.l2 l53 P0 := by
  unfold slope
  rw [l53_ok]
end FM06.Dyadic

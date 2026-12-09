import RawArithmetic
open FM06.Raw
def factors7 : Factors := ⟨[7],fun p => if p = 7 then 1 else 0⟩
-- 2 has order 3 modulo 7; 3^2 mod 7 = 2.
def good7 : RankData := ⟨fun _ => 2,fun _ => 3,fun _ _ => 1,fun _ _ => 1⟩
theorem smokePrime : primeBit 7 = true := by decide
theorem smokeFactor : rawFactorCheck 7 factors7 = true := by decide
theorem smokeFull : rawFullCheck 7 3 13 factors7 good7 = true := by decide
theorem smokeBad : rawFullCheck 7 3 13 factors7 {good7 with inverse := fun _ _ => 0} = false := by decide
#print axioms smokePrime
#print axioms smokeFactor
#print axioms smokeFull
#print axioms smokeBad

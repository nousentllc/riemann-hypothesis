import LLS.Bach2.Sound
import Block2048

namespace W03Analytic.Block2048
open LLS.Check

theorem factor_cost :
    sumDiv 2048 (wList (mkBD 1024 2048 2050)) 0 = 230533052288 ∧
    sumDiv 2049 (wList (mkBD 1024 2048 2050)) 0 = 146633308328 := by
  rw [data_eq, weights_eq]
  decide +kernel

theorem interval_sound : ∀ q : Nat, 2048 ≤ q → q < 2050 → LLS.Good2 q :=
  blockOK_sound 1024 2048 2050 (by decide) (by decide) block_ok

#check block_ok
#check interval_sound
#print axioms block_ok
#print axioms factor_cost
#print axioms interval_sound
end W03Analytic.Block2048

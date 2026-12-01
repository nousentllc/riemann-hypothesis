import LLS.Bach2.Sound
import Block287

namespace W03Analytic.Block287
open LLS.Check

theorem factor_cost : sumDiv 287 (wList (mkBD 1024 287 288)) 0 = 85060280937 := by
  rw [data_eq, weights_eq]
  decide +kernel

theorem interval_sound : ∀ q : Nat, 287 ≤ q → q < 288 → LLS.Good2 q :=
  blockOK_sound 1024 287 288 (by decide) (by decide) block_ok

#check block_ok
#check interval_sound
#print axioms block_ok
#print axioms factor_cost
#print axioms interval_sound
end W03Analytic.Block287

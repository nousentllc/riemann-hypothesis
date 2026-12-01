import LLS.Bach2.Sound
import Block113570441

namespace W03Uniform.B113570441
open LLS.Check

theorem interval_sound : ∀ q : Nat, 113570441 ≤ q → q < 113681349 → LLS.Good2 q :=
  blockOK_sound 1024 113570441 113681349 (by decide) (by decide) block_ok

#check uniform_ok
#check block_ok
#check interval_sound
#print axioms uniform_ok
#print axioms block_ok
#print axioms interval_sound
end W03Uniform.B113570441

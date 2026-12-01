import Chunk0DenseFamily00
import Chunk0.Prefix
import LLS.Bach2.Sound
namespace FM06.Lower.C0.Chunk0Dense
open LLS.Check W03Uniform FM06.Chunk0
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
theorem join {xs ys : BlockList} (a : accepted 1024 xs) (b : accepted 1024 ys) :
    accepted 1024 (xs ++ ys) := by
  intro p hp; exact (List.mem_append.mp hp).elim (a p) (b p)
def schedule : BlockList := N275.blocks
theorem all_blocks : accepted 1024 schedule := N275.all_blocks
theorem row_count : schedule.length = 22 := by decide +kernel
theorem linked_segment : linked 10 126539 123861 schedule = true := by decide +kernel
theorem go_segment : go 1024 10 126539 23 123861 = true :=
  go_of_linked 1024 10 126539 schedule 123861 23 linked_segment all_blocks
    (by rw [row_count]; decide)
theorem sound : ∀ q, 123861 ≤ q → q < 126539 → LLS.Good2 q := by
  intro q hq hhi
  exact go_sound 1024 10 126539 (by decide) 23 123861 (by decide) go_segment q hq hhi
theorem linked_full : linkedTo 10 (2 ^ 17) 123861 126539 schedule = true := by decide +kernel
theorem peel_tail (f : Nat) : go 1024 10 (2 ^ 17) (f + 22) 123861 = true ↔
    go 1024 10 (2 ^ 17) f 126539 = true := by
  rw [← row_count]
  exact ⟨go_tail_of_linkedTo _ _ _ _ _ 123861 126539 linked_full,
    go_of_linkedTo _ _ _ _ _ 123861 126539 linked_full all_blocks⟩
#check go_segment
#check sound
#check peel_tail
#print axioms all_blocks
#print axioms go_segment
#print axioms sound
#print axioms peel_tail
end FM06.Lower.C0.Chunk0Dense

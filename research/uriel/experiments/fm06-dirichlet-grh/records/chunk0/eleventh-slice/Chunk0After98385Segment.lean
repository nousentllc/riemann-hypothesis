import Chunk0After98385Family00
import Chunk0After98385Family01
import Chunk0After98385Family02
import Chunk0After98385Family03
import Chunk0.Prefix
import LLS.Bach2.Sound
namespace FM06.Lower.C0.Chunk0After98385
open LLS.Check W03Uniform FM06.Chunk0
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
theorem join {xs ys : BlockList} (a : accepted 1024 xs) (b : accepted 1024 ys) :
    accepted 1024 (xs ++ ys) := by
  intro p hp; exact (List.mem_append.mp hp).elim (a p) (b p)
def schedule : BlockList := (((N264.blocks ++ N265.blocks) ++ (N266.blocks ++ (N267.blocks ++ N268.blocks))) ++ ((N269.blocks ++ (N270.blocks ++ N271.blocks)) ++ (N272.blocks ++ (N273.blocks ++ N274.blocks))))
theorem all_blocks : accepted 1024 schedule := (join (join (join N264.all_blocks N265.all_blocks) (join N266.all_blocks (join N267.all_blocks N268.all_blocks))) (join (join N269.all_blocks (join N270.all_blocks N271.all_blocks)) (join N272.all_blocks (join N273.all_blocks N274.all_blocks))))
theorem row_count : schedule.length = 237 := by decide +kernel
theorem linked_segment : linked 10 123861 98385 schedule = true := by decide +kernel
theorem go_segment : go 1024 10 123861 238 98385 = true :=
  go_of_linked 1024 10 123861 schedule 98385 238 linked_segment all_blocks
    (by rw [row_count]; decide)
theorem sound : ∀ q, 98385 ≤ q → q < 123861 → LLS.Good2 q := by
  intro q hq hhi
  exact go_sound 1024 10 123861 (by decide) 238 98385 (by decide) go_segment q hq hhi
theorem linked_full : linkedTo 10 (2 ^ 17) 98385 123861 schedule = true := by decide +kernel
theorem peel_tail (f : Nat) : go 1024 10 (2 ^ 17) (f + 237) 98385 = true ↔
    go 1024 10 (2 ^ 17) f 123861 = true := by
  rw [← row_count]
  exact ⟨go_tail_of_linkedTo _ _ _ _ _ 98385 123861 linked_full,
    go_of_linkedTo _ _ _ _ _ 98385 123861 linked_full all_blocks⟩
#check go_segment
#check sound
#check peel_tail
#print axioms all_blocks
#print axioms go_segment
#print axioms sound
#print axioms peel_tail
end FM06.Lower.C0.Chunk0After98385

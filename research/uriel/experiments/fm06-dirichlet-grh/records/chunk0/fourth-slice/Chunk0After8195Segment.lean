import Chunk0After8195Family00
import Chunk0After8195Family01
import Chunk0After8195Family02
import Chunk0.Prefix
import LLS.Bach2.Sound
namespace FM06.Lower.C0.Chunk0After8195
open LLS.Check W03Uniform FM06.Chunk0
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
theorem join {xs ys : BlockList} (a : accepted 1024 xs) (b : accepted 1024 ys) :
    accepted 1024 (xs ++ ys) := by
  intro p hp; exact (List.mem_append.mp hp).elim (a p) (b p)
def schedule : BlockList := (((N162.blocks ++ N163.blocks) ++ (N164.blocks ++ N165.blocks)) ++ ((N166.blocks ++ N167.blocks) ++ (N168.blocks ++ (N169.blocks ++ N170.blocks))))
theorem all_blocks : accepted 1024 schedule := (join (join (join N162.all_blocks N163.all_blocks) (join N164.all_blocks N165.all_blocks)) (join (join N166.all_blocks N167.all_blocks) (join N168.all_blocks (join N169.all_blocks N170.all_blocks))))
theorem row_count : schedule.length = 242 := by decide +kernel
theorem linked_segment : linked 10 10245 8195 schedule = true := by decide +kernel
theorem go_segment : go 1024 10 10245 243 8195 = true :=
  go_of_linked 1024 10 10245 schedule 8195 243 linked_segment all_blocks
    (by rw [row_count]; decide)
theorem sound : ∀ q, 8195 ≤ q → q < 10245 → LLS.Good2 q := by
  intro q hq hhi
  exact go_sound 1024 10 10245 (by decide) 243 8195 (by decide) go_segment q hq hhi
theorem linked_full : linkedTo 10 (2 ^ 17) 8195 10245 schedule = true := by decide +kernel
theorem peel_tail (f : Nat) : go 1024 10 (2 ^ 17) (f + 242) 8195 = true ↔
    go 1024 10 (2 ^ 17) f 10245 = true := by
  rw [← row_count]
  exact ⟨go_tail_of_linkedTo _ _ _ _ _ 8195 10245 linked_full,
    go_of_linkedTo _ _ _ _ _ 8195 10245 linked_full all_blocks⟩
#check go_segment
#check sound
#check peel_tail
#print axioms all_blocks
#print axioms go_segment
#print axioms sound
#print axioms peel_tail
end FM06.Lower.C0.Chunk0After8195

import Chunk0After49169Family00
import Chunk0After49169Family01
import Chunk0After49169Family02
import Chunk0After49169Family03
import Chunk0After49169Family04
import Chunk0.Prefix
import LLS.Bach2.Sound
namespace FM06.Lower.C0.Chunk0After49169
open LLS.Check W03Uniform FM06.Chunk0
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
theorem join {xs ys : BlockList} (a : accepted 1024 xs) (b : accepted 1024 ys) :
    accepted 1024 (xs ++ ys) := by
  intro p hp; exact (List.mem_append.mp hp).elim (a p) (b p)
def schedule : BlockList := (((N233.blocks ++ (N234.blocks ++ N235.blocks)) ++ (N236.blocks ++ (N237.blocks ++ N238.blocks))) ++ ((N239.blocks ++ (N240.blocks ++ N241.blocks)) ++ ((N242.blocks ++ N243.blocks) ++ (N244.blocks ++ N245.blocks))))
theorem all_blocks : accepted 1024 schedule := (join (join (join N233.all_blocks (join N234.all_blocks N235.all_blocks)) (join N236.all_blocks (join N237.all_blocks N238.all_blocks))) (join (join N239.all_blocks (join N240.all_blocks N241.all_blocks)) (join (join N242.all_blocks N243.all_blocks) (join N244.all_blocks N245.all_blocks))))
theorem row_count : schedule.length = 298 := by decide +kernel
theorem linked_segment : linked 10 65595 49169 schedule = true := by decide +kernel
theorem go_segment : go 1024 10 65595 299 49169 = true :=
  go_of_linked 1024 10 65595 schedule 49169 299 linked_segment all_blocks
    (by rw [row_count]; decide)
theorem sound : ∀ q, 49169 ≤ q → q < 65595 → LLS.Good2 q := by
  intro q hq hhi
  exact go_sound 1024 10 65595 (by decide) 299 49169 (by decide) go_segment q hq hhi
theorem linked_full : linkedTo 10 (2 ^ 17) 49169 65595 schedule = true := by decide +kernel
theorem peel_tail (f : Nat) : go 1024 10 (2 ^ 17) (f + 298) 49169 = true ↔
    go 1024 10 (2 ^ 17) f 65595 = true := by
  rw [← row_count]
  exact ⟨go_tail_of_linkedTo _ _ _ _ _ 49169 65595 linked_full,
    go_of_linkedTo _ _ _ _ _ 49169 65595 linked_full all_blocks⟩
#check go_segment
#check sound
#check peel_tail
#print axioms all_blocks
#print axioms go_segment
#print axioms sound
#print axioms peel_tail
end FM06.Lower.C0.Chunk0After49169

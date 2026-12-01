import Chunk0After16389Family00
import Chunk0After16389Family01
import Chunk0After16389Family02
import Chunk0After16389Family03
import Chunk0After16389Family04
import Chunk0After16389Family05
import Chunk0.Prefix
import LLS.Bach2.Sound
namespace FM06.Lower.C0.Chunk0After16389
open LLS.Check W03Uniform FM06.Chunk0
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
theorem join {xs ys : BlockList} (a : accepted 1024 xs) (b : accepted 1024 ys) :
    accepted 1024 (xs ++ ys) := by
  intro p hp; exact (List.mem_append.mp hp).elim (a p) (b p)
def schedule : BlockList := ((((N188.blocks ++ N189.blocks) ++ (N190.blocks ++ N191.blocks)) ++ ((N192.blocks ++ N193.blocks) ++ (N194.blocks ++ N195.blocks))) ++ (((N196.blocks ++ N197.blocks) ++ (N198.blocks ++ N199.blocks)) ++ ((N200.blocks ++ N201.blocks) ++ (N202.blocks ++ (N203.blocks ++ N204.blocks)))))
theorem all_blocks : accepted 1024 schedule := (join (join (join (join N188.all_blocks N189.all_blocks) (join N190.all_blocks N191.all_blocks)) (join (join N192.all_blocks N193.all_blocks) (join N194.all_blocks N195.all_blocks))) (join (join (join N196.all_blocks N197.all_blocks) (join N198.all_blocks N199.all_blocks)) (join (join N200.all_blocks N201.all_blocks) (join N202.all_blocks (join N203.all_blocks N204.all_blocks)))))
theorem row_count : schedule.length = 426 := by decide +kernel
theorem linked_segment : linked 10 24580 16389 schedule = true := by decide +kernel
theorem go_segment : go 1024 10 24580 427 16389 = true :=
  go_of_linked 1024 10 24580 schedule 16389 427 linked_segment all_blocks
    (by rw [row_count]; decide)
theorem sound : ∀ q, 16389 ≤ q → q < 24580 → LLS.Good2 q := by
  intro q hq hhi
  exact go_sound 1024 10 24580 (by decide) 427 16389 (by decide) go_segment q hq hhi
theorem linked_full : linkedTo 10 (2 ^ 17) 16389 24580 schedule = true := by decide +kernel
theorem peel_tail (f : Nat) : go 1024 10 (2 ^ 17) (f + 426) 16389 = true ↔
    go 1024 10 (2 ^ 17) f 24580 = true := by
  rw [← row_count]
  exact ⟨go_tail_of_linkedTo _ _ _ _ _ 16389 24580 linked_full,
    go_of_linkedTo _ _ _ _ _ 16389 24580 linked_full all_blocks⟩
#check go_segment
#check sound
#check peel_tail
#print axioms all_blocks
#print axioms go_segment
#print axioms sound
#print axioms peel_tail
end FM06.Lower.C0.Chunk0After16389

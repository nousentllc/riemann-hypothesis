import Chunk0Family00
import Chunk0Family01
import Chunk0Family02
import Chunk0Family03
import Chunk0Family04
import Chunk0Family05
import Chunk0Family06
import Chunk0.Prefix
import LLS.Bach2.Sound
namespace FM06.Lower.C0
open LLS.Check W03Uniform FM06.Chunk0
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
theorem join {xs ys : BlockList} (a : accepted 1024 xs) (b : accepted 1024 ys) :
    accepted 1024 (xs ++ ys) := by
  intro p hp; exact (List.mem_append.mp hp).elim (a p) (b p)
def schedule : BlockList := ((((N96.blocks ++ N97.blocks) ++ (N98.blocks ++ (N99.blocks ++ N100.blocks))) ++ ((N101.blocks ++ N102.blocks) ++ (N103.blocks ++ (N104.blocks ++ N105.blocks)))) ++ (((N106.blocks ++ N107.blocks) ++ (N108.blocks ++ (N109.blocks ++ N110.blocks))) ++ ((N111.blocks ++ (N112.blocks ++ N113.blocks)) ++ (N114.blocks ++ (N115.blocks ++ N116.blocks)))))
theorem all_blocks : accepted 1024 schedule := (join (join (join (join N96.all_blocks N97.all_blocks) (join N98.all_blocks (join N99.all_blocks N100.all_blocks))) (join (join N101.all_blocks N102.all_blocks) (join N103.all_blocks (join N104.all_blocks N105.all_blocks)))) (join (join (join N106.all_blocks N107.all_blocks) (join N108.all_blocks (join N109.all_blocks N110.all_blocks))) (join (join N111.all_blocks (join N112.all_blocks N113.all_blocks)) (join N114.all_blocks (join N115.all_blocks N116.all_blocks)))))
theorem row_count : schedule.length = 1024 := by decide +kernel
theorem linked_segment : linked 10 2048 1024 schedule = true := by decide +kernel
theorem go_segment : go 1024 10 2048 1025 1024 = true :=
  go_of_linked 1024 10 2048 schedule 1024 1025 linked_segment all_blocks
    (by rw [row_count]; decide)
theorem sound : ∀ q, 1024 ≤ q → q < 2048 → LLS.Good2 q := by
  intro q hq hhi
  exact go_sound 1024 10 2048 (by decide) 1025 1024 (by decide) go_segment q hq hhi
theorem linked_full : linkedTo 10 (2 ^ 17) 1024 2048 schedule = true := by decide +kernel
theorem peel_tail (f : Nat) : go 1024 10 (2 ^ 17) (f + 1024) 1024 = true ↔
    go 1024 10 (2 ^ 17) f 2048 = true := by
  rw [← row_count]
  exact ⟨go_tail_of_linkedTo _ _ _ _ _ 1024 2048 linked_full,
    go_of_linkedTo _ _ _ _ _ 1024 2048 linked_full all_blocks⟩
#check go_segment
#check sound
#check peel_tail
#print axioms all_blocks
#print axioms go_segment
#print axioms sound
#print axioms peel_tail
end FM06.Lower.C0

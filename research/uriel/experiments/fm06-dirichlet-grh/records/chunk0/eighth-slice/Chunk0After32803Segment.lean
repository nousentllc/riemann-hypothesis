import Chunk0After32803Family00
import Chunk0After32803Family01
import Chunk0After32803Family02
import Chunk0After32803Family03
import Chunk0After32803Family04
import Chunk0After32803Family05
import Chunk0.Prefix
import LLS.Bach2.Sound
namespace FM06.Lower.C0.Chunk0After32803
open LLS.Check W03Uniform FM06.Chunk0
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
theorem join {xs ys : BlockList} (a : accepted 1024 xs) (b : accepted 1024 ys) :
    accepted 1024 (xs ++ ys) := by
  intro p hp; exact (List.mem_append.mp hp).elim (a p) (b p)
def schedule : BlockList := ((((N216.blocks ++ N217.blocks) ++ (N218.blocks ++ N219.blocks)) ++ ((N220.blocks ++ N221.blocks) ++ (N222.blocks ++ (N223.blocks ++ N224.blocks)))) ++ (((N225.blocks ++ N226.blocks) ++ (N227.blocks ++ N228.blocks)) ++ ((N229.blocks ++ N230.blocks) ++ (N231.blocks ++ (N232.blocks ++ N233.blocks)))))
theorem all_blocks : accepted 1024 schedule := (join (join (join (join N216.all_blocks N217.all_blocks) (join N218.all_blocks N219.all_blocks)) (join (join N220.all_blocks N221.all_blocks) (join N222.all_blocks (join N223.all_blocks N224.all_blocks)))) (join (join (join N225.all_blocks N226.all_blocks) (join N227.all_blocks N228.all_blocks)) (join (join N229.all_blocks N230.all_blocks) (join N231.all_blocks (join N232.all_blocks N233.all_blocks)))))
theorem row_count : schedule.length = 420 := by decide +kernel
theorem linked_segment : linked 10 49169 32803 schedule = true := by decide +kernel
theorem go_segment : go 1024 10 49169 421 32803 = true :=
  go_of_linked 1024 10 49169 schedule 32803 421 linked_segment all_blocks
    (by rw [row_count]; decide)
theorem sound : ∀ q, 32803 ≤ q → q < 49169 → LLS.Good2 q := by
  intro q hq hhi
  exact go_sound 1024 10 49169 (by decide) 421 32803 (by decide) go_segment q hq hhi
theorem linked_full : linkedTo 10 (2 ^ 17) 32803 49169 schedule = true := by decide +kernel
theorem peel_tail (f : Nat) : go 1024 10 (2 ^ 17) (f + 420) 32803 = true ↔
    go 1024 10 (2 ^ 17) f 49169 = true := by
  rw [← row_count]
  exact ⟨go_tail_of_linkedTo _ _ _ _ _ 32803 49169 linked_full,
    go_of_linkedTo _ _ _ _ _ 32803 49169 linked_full all_blocks⟩
#check go_segment
#check sound
#check peel_tail
#print axioms all_blocks
#print axioms go_segment
#print axioms sound
#print axioms peel_tail
end FM06.Lower.C0.Chunk0After32803

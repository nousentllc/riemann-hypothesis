import Chunk0NextFamily00
import Chunk0NextFamily01
import Chunk0NextFamily02
import Chunk0NextFamily03
import Chunk0NextFamily04
import Chunk0NextFamily05
import Chunk0NextFamily06
import Chunk0NextFamily07
import Chunk0.Prefix
import LLS.Bach2.Sound
namespace FM06.Lower.C0.Chunk0Next
open LLS.Check W03Uniform FM06.Chunk0
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
theorem join {xs ys : BlockList} (a : accepted 1024 xs) (b : accepted 1024 ys) :
    accepted 1024 (xs ++ ys) := by
  intro p hp; exact (List.mem_append.mp hp).elim (a p) (b p)
def schedule : BlockList := ((((N116.blocks ++ N117.blocks) ++ (N118.blocks ++ (N119.blocks ++ N120.blocks))) ++ ((N121.blocks ++ (N122.blocks ++ N123.blocks)) ++ (N124.blocks ++ (N125.blocks ++ N126.blocks)))) ++ (((N127.blocks ++ (N128.blocks ++ N129.blocks)) ++ (N130.blocks ++ (N131.blocks ++ N132.blocks))) ++ ((N133.blocks ++ (N134.blocks ++ N135.blocks)) ++ (N136.blocks ++ (N137.blocks ++ N138.blocks)))))
theorem all_blocks : accepted 1024 schedule := (join (join (join (join N116.all_blocks N117.all_blocks) (join N118.all_blocks (join N119.all_blocks N120.all_blocks))) (join (join N121.all_blocks (join N122.all_blocks N123.all_blocks)) (join N124.all_blocks (join N125.all_blocks N126.all_blocks)))) (join (join (join N127.all_blocks (join N128.all_blocks N129.all_blocks)) (join N130.all_blocks (join N131.all_blocks N132.all_blocks))) (join (join N133.all_blocks (join N134.all_blocks N135.all_blocks)) (join N136.all_blocks (join N137.all_blocks N138.all_blocks)))))
theorem row_count : schedule.length = 854 := by decide +kernel
theorem linked_segment : linked 10 4098 2048 schedule = true := by decide +kernel
theorem go_segment : go 1024 10 4098 855 2048 = true :=
  go_of_linked 1024 10 4098 schedule 2048 855 linked_segment all_blocks
    (by rw [row_count]; decide)
theorem sound : ∀ q, 2048 ≤ q → q < 4098 → LLS.Good2 q := by
  intro q hq hhi
  exact go_sound 1024 10 4098 (by decide) 855 2048 (by decide) go_segment q hq hhi
theorem linked_full : linkedTo 10 (2 ^ 17) 2048 4098 schedule = true := by decide +kernel
theorem peel_tail (f : Nat) : go 1024 10 (2 ^ 17) (f + 854) 2048 = true ↔
    go 1024 10 (2 ^ 17) f 4098 = true := by
  rw [← row_count]
  exact ⟨go_tail_of_linkedTo _ _ _ _ _ 2048 4098 linked_full,
    go_of_linkedTo _ _ _ _ _ 2048 4098 linked_full all_blocks⟩
#check go_segment
#check sound
#check peel_tail
#print axioms all_blocks
#print axioms go_segment
#print axioms sound
#print axioms peel_tail
end FM06.Lower.C0.Chunk0Next

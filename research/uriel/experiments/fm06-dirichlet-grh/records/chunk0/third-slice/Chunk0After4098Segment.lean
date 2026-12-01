import Chunk0After4098Family00
import Chunk0After4098Family01
import Chunk0After4098Family02
import Chunk0After4098Family03
import Chunk0After4098Family04
import Chunk0After4098Family05
import Chunk0After4098Family06
import Chunk0After4098Family07
import Chunk0After4098Family08
import Chunk0.Prefix
import LLS.Bach2.Sound
namespace FM06.Lower.C0.Chunk0After4098
open LLS.Check W03Uniform FM06.Chunk0
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
theorem join {xs ys : BlockList} (a : accepted 1024 xs) (b : accepted 1024 ys) :
    accepted 1024 (xs ++ ys) := by
  intro p hp; exact (List.mem_append.mp hp).elim (a p) (b p)
def schedule : BlockList := ((((N138.blocks ++ (N139.blocks ++ N140.blocks)) ++ (N141.blocks ++ (N142.blocks ++ N143.blocks))) ++ ((N144.blocks ++ (N145.blocks ++ N146.blocks)) ++ (N147.blocks ++ (N148.blocks ++ N149.blocks)))) ++ (((N150.blocks ++ (N151.blocks ++ N152.blocks)) ++ (N153.blocks ++ (N154.blocks ++ N155.blocks))) ++ ((N156.blocks ++ (N157.blocks ++ N158.blocks)) ++ ((N159.blocks ++ N160.blocks) ++ (N161.blocks ++ N162.blocks)))))
theorem all_blocks : accepted 1024 schedule := (join (join (join (join N138.all_blocks (join N139.all_blocks N140.all_blocks)) (join N141.all_blocks (join N142.all_blocks N143.all_blocks))) (join (join N144.all_blocks (join N145.all_blocks N146.all_blocks)) (join N147.all_blocks (join N148.all_blocks N149.all_blocks)))) (join (join (join N150.all_blocks (join N151.all_blocks N152.all_blocks)) (join N153.all_blocks (join N154.all_blocks N155.all_blocks))) (join (join N156.all_blocks (join N157.all_blocks N158.all_blocks)) (join (join N159.all_blocks N160.all_blocks) (join N161.all_blocks N162.all_blocks)))))
theorem row_count : schedule.length = 778 := by decide +kernel
theorem linked_segment : linked 10 8195 4098 schedule = true := by decide +kernel
theorem go_segment : go 1024 10 8195 779 4098 = true :=
  go_of_linked 1024 10 8195 schedule 4098 779 linked_segment all_blocks
    (by rw [row_count]; decide)
theorem sound : ∀ q, 4098 ≤ q → q < 8195 → LLS.Good2 q := by
  intro q hq hhi
  exact go_sound 1024 10 8195 (by decide) 779 4098 (by decide) go_segment q hq hhi
theorem linked_full : linkedTo 10 (2 ^ 17) 4098 8195 schedule = true := by decide +kernel
theorem peel_tail (f : Nat) : go 1024 10 (2 ^ 17) (f + 778) 4098 = true ↔
    go 1024 10 (2 ^ 17) f 8195 = true := by
  rw [← row_count]
  exact ⟨go_tail_of_linkedTo _ _ _ _ _ 4098 8195 linked_full,
    go_of_linkedTo _ _ _ _ _ 4098 8195 linked_full all_blocks⟩
#check go_segment
#check sound
#check peel_tail
#print axioms all_blocks
#print axioms go_segment
#print axioms sound
#print axioms peel_tail
end FM06.Lower.C0.Chunk0After4098

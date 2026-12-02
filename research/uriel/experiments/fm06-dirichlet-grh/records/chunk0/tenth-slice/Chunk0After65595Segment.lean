import Chunk0After65595Family00
import Chunk0After65595Family01
import Chunk0After65595Family02
import Chunk0After65595Family03
import Chunk0After65595Family04
import Chunk0After65595Family05
import Chunk0After65595Family06
import Chunk0.Prefix
import LLS.Bach2.Sound
namespace FM06.Lower.C0.Chunk0After65595
open LLS.Check W03Uniform FM06.Chunk0
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
theorem join {xs ys : BlockList} (a : accepted 1024 xs) (b : accepted 1024 ys) :
    accepted 1024 (xs ++ ys) := by
  intro p hp; exact (List.mem_append.mp hp).elim (a p) (b p)
def schedule : BlockList := ((((N246.blocks ++ N247.blocks) ++ (N248.blocks ++ N249.blocks)) ++ ((N250.blocks ++ N251.blocks) ++ (N252.blocks ++ (N253.blocks ++ N254.blocks)))) ++ (((N255.blocks ++ N256.blocks) ++ (N257.blocks ++ (N258.blocks ++ N259.blocks))) ++ ((N260.blocks ++ N261.blocks) ++ (N262.blocks ++ (N263.blocks ++ N264.blocks)))))
theorem all_blocks : accepted 1024 schedule := (join (join (join (join N246.all_blocks N247.all_blocks) (join N248.all_blocks N249.all_blocks)) (join (join N250.all_blocks N251.all_blocks) (join N252.all_blocks (join N253.all_blocks N254.all_blocks)))) (join (join (join N255.all_blocks N256.all_blocks) (join N257.all_blocks (join N258.all_blocks N259.all_blocks))) (join (join N260.all_blocks N261.all_blocks) (join N262.all_blocks (join N263.all_blocks N264.all_blocks)))))
theorem row_count : schedule.length = 418 := by decide +kernel
theorem linked_segment : linked 10 98385 65595 schedule = true := by decide +kernel
theorem go_segment : go 1024 10 98385 419 65595 = true :=
  go_of_linked 1024 10 98385 schedule 65595 419 linked_segment all_blocks
    (by rw [row_count]; decide)
theorem sound : ∀ q, 65595 ≤ q → q < 98385 → LLS.Good2 q := by
  intro q hq hhi
  exact go_sound 1024 10 98385 (by decide) 419 65595 (by decide) go_segment q hq hhi
theorem linked_full : linkedTo 10 (2 ^ 17) 65595 98385 schedule = true := by decide +kernel
theorem peel_tail (f : Nat) : go 1024 10 (2 ^ 17) (f + 418) 65595 = true ↔
    go 1024 10 (2 ^ 17) f 98385 = true := by
  rw [← row_count]
  exact ⟨go_tail_of_linkedTo _ _ _ _ _ 65595 98385 linked_full,
    go_of_linkedTo _ _ _ _ _ 65595 98385 linked_full all_blocks⟩
#check go_segment
#check sound
#check peel_tail
#print axioms all_blocks
#print axioms go_segment
#print axioms sound
#print axioms peel_tail
end FM06.Lower.C0.Chunk0After65595

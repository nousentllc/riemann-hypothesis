import Chunk0After10245Family00
import Chunk0After10245Family01
import Chunk0After10245Family02
import Chunk0After10245Family03
import Chunk0After10245Family04
import Chunk0After10245Family05
import Chunk0After10245Family06
import Chunk0.Prefix
import LLS.Bach2.Sound
namespace FM06.Lower.C0.Chunk0After10245
open LLS.Check W03Uniform FM06.Chunk0
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
theorem join {xs ys : BlockList} (a : accepted 1024 xs) (b : accepted 1024 ys) :
    accepted 1024 (xs ++ ys) := by
  intro p hp; exact (List.mem_append.mp hp).elim (a p) (b p)
def schedule : BlockList := ((((N170.blocks ++ N171.blocks) ++ (N172.blocks ++ N173.blocks)) ++ ((N174.blocks ++ N175.blocks) ++ (N176.blocks ++ (N177.blocks ++ N178.blocks)))) ++ (((N179.blocks ++ N180.blocks) ++ (N181.blocks ++ (N182.blocks ++ N183.blocks))) ++ ((N184.blocks ++ N185.blocks) ++ (N186.blocks ++ (N187.blocks ++ N188.blocks)))))
theorem all_blocks : accepted 1024 schedule := (join (join (join (join N170.all_blocks N171.all_blocks) (join N172.all_blocks N173.all_blocks)) (join (join N174.all_blocks N175.all_blocks) (join N176.all_blocks (join N177.all_blocks N178.all_blocks)))) (join (join (join N179.all_blocks N180.all_blocks) (join N181.all_blocks (join N182.all_blocks N183.all_blocks))) (join (join N184.all_blocks N185.all_blocks) (join N186.all_blocks (join N187.all_blocks N188.all_blocks)))))
theorem row_count : schedule.length = 501 := by decide +kernel
theorem linked_segment : linked 10 16389 10245 schedule = true := by decide +kernel
theorem go_segment : go 1024 10 16389 502 10245 = true :=
  go_of_linked 1024 10 16389 schedule 10245 502 linked_segment all_blocks
    (by rw [row_count]; decide)
theorem sound : ∀ q, 10245 ≤ q → q < 16389 → LLS.Good2 q := by
  intro q hq hhi
  exact go_sound 1024 10 16389 (by decide) 502 10245 (by decide) go_segment q hq hhi
theorem linked_full : linkedTo 10 (2 ^ 17) 10245 16389 schedule = true := by decide +kernel
theorem peel_tail (f : Nat) : go 1024 10 (2 ^ 17) (f + 501) 10245 = true ↔
    go 1024 10 (2 ^ 17) f 16389 = true := by
  rw [← row_count]
  exact ⟨go_tail_of_linkedTo _ _ _ _ _ 10245 16389 linked_full,
    go_of_linkedTo _ _ _ _ _ 10245 16389 linked_full all_blocks⟩
#check go_segment
#check sound
#check peel_tail
#print axioms all_blocks
#print axioms go_segment
#print axioms sound
#print axioms peel_tail
end FM06.Lower.C0.Chunk0After10245

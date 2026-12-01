import Chunk0After24580Family00
import Chunk0After24580Family01
import Chunk0After24580Family02
import Chunk0After24580Family03
import Chunk0After24580Family04
import Chunk0.Prefix
import LLS.Bach2.Sound
namespace FM06.Lower.C0.Chunk0After24580
open LLS.Check W03Uniform FM06.Chunk0
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
theorem join {xs ys : BlockList} (a : accepted 1024 xs) (b : accepted 1024 ys) :
    accepted 1024 (xs ++ ys) := by
  intro p hp; exact (List.mem_append.mp hp).elim (a p) (b p)
def schedule : BlockList := (((N204.blocks ++ (N205.blocks ++ N206.blocks)) ++ (N207.blocks ++ (N208.blocks ++ N209.blocks))) ++ ((N210.blocks ++ (N211.blocks ++ N212.blocks)) ++ ((N213.blocks ++ N214.blocks) ++ (N215.blocks ++ N216.blocks))))
theorem all_blocks : accepted 1024 schedule := (join (join (join N204.all_blocks (join N205.all_blocks N206.all_blocks)) (join N207.all_blocks (join N208.all_blocks N209.all_blocks))) (join (join N210.all_blocks (join N211.all_blocks N212.all_blocks)) (join (join N213.all_blocks N214.all_blocks) (join N215.all_blocks N216.all_blocks))))
theorem row_count : schedule.length = 300 := by decide +kernel
theorem linked_segment : linked 10 32771 24580 schedule = true := by decide +kernel
theorem go_segment : go 1024 10 32771 301 24580 = true :=
  go_of_linked 1024 10 32771 schedule 24580 301 linked_segment all_blocks
    (by rw [row_count]; decide)
theorem sound : ∀ q, 24580 ≤ q → q < 32771 → LLS.Good2 q := by
  intro q hq hhi
  exact go_sound 1024 10 32771 (by decide) 301 24580 (by decide) go_segment q hq hhi
theorem linked_full : linkedTo 10 (2 ^ 17) 24580 32771 schedule = true := by decide +kernel
theorem peel_tail (f : Nat) : go 1024 10 (2 ^ 17) (f + 300) 24580 = true ↔
    go 1024 10 (2 ^ 17) f 32771 = true := by
  rw [← row_count]
  exact ⟨go_tail_of_linkedTo _ _ _ _ _ 24580 32771 linked_full,
    go_of_linkedTo _ _ _ _ _ 24580 32771 linked_full all_blocks⟩
#check go_segment
#check sound
#check peel_tail
#print axioms all_blocks
#print axioms go_segment
#print axioms sound
#print axioms peel_tail
end FM06.Lower.C0.Chunk0After24580

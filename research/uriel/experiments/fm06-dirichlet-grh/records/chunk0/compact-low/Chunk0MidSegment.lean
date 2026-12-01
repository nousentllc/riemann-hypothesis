import Chunk0MidFamily00
import Chunk0MidFamily01
import Chunk0MidFamily02
import Chunk0MidFamily03
import Chunk0MidFamily04
import Chunk0MidFamily05
import Chunk0MidFamily06
import Chunk0MidFamily07
import Chunk0MidFamily08
import Chunk0MidFamily09
import Chunk0MidFamily10
import Chunk0.Prefix
import LLS.Bach2.Sound
namespace FM06.Lower.C0.Chunk0Mid
open LLS.Check W03Uniform FM06.Chunk0
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
theorem join {xs ys : BlockList} (a : accepted 1024 xs) (b : accepted 1024 ys) :
    accepted 1024 (xs ++ ys) := by
  intro p hp; exact (List.mem_append.mp hp).elim (a p) (b p)
def schedule : BlockList := (((((N64.blocks ++ N65.blocks) ++ (N66.blocks ++ N67.blocks)) ++ ((N68.blocks ++ N69.blocks) ++ (N70.blocks ++ N71.blocks))) ++ (((N72.blocks ++ N73.blocks) ++ (N74.blocks ++ N75.blocks)) ++ ((N76.blocks ++ N77.blocks) ++ (N78.blocks ++ N79.blocks)))) ++ ((((N80.blocks ++ N81.blocks) ++ (N82.blocks ++ N83.blocks)) ++ ((N84.blocks ++ N85.blocks) ++ (N86.blocks ++ N87.blocks))) ++ (((N88.blocks ++ N89.blocks) ++ (N90.blocks ++ N91.blocks)) ++ ((N92.blocks ++ N93.blocks) ++ (N94.blocks ++ (N95.blocks ++ N96.blocks))))))
theorem all_blocks : accepted 1024 schedule := (join (join (join (join (join N64.all_blocks N65.all_blocks) (join N66.all_blocks N67.all_blocks)) (join (join N68.all_blocks N69.all_blocks) (join N70.all_blocks N71.all_blocks))) (join (join (join N72.all_blocks N73.all_blocks) (join N74.all_blocks N75.all_blocks)) (join (join N76.all_blocks N77.all_blocks) (join N78.all_blocks N79.all_blocks)))) (join (join (join (join N80.all_blocks N81.all_blocks) (join N82.all_blocks N83.all_blocks)) (join (join N84.all_blocks N85.all_blocks) (join N86.all_blocks N87.all_blocks))) (join (join (join N88.all_blocks N89.all_blocks) (join N90.all_blocks N91.all_blocks)) (join (join N92.all_blocks N93.all_blocks) (join N94.all_blocks (join N95.all_blocks N96.all_blocks))))))
theorem row_count : schedule.length = 737 := by decide +kernel
theorem linked_segment : linked 10 1024 287 schedule = true := by decide +kernel
theorem go_segment : go 1024 10 1024 738 287 = true :=
  go_of_linked 1024 10 1024 schedule 287 738 linked_segment all_blocks
    (by rw [row_count]; decide)
theorem sound : ∀ q, 287 ≤ q → q < 1024 → LLS.Good2 q := by
  intro q hq hhi
  exact go_sound 1024 10 1024 (by decide) 738 287 (by decide) go_segment q hq hhi
theorem linked_full : linkedTo 10 (2 ^ 17) 287 1024 schedule = true := by decide +kernel
theorem peel_tail (f : Nat) : go 1024 10 (2 ^ 17) (f + 737) 287 = true ↔
    go 1024 10 (2 ^ 17) f 1024 = true := by
  rw [← row_count]
  exact ⟨go_tail_of_linkedTo _ _ _ _ _ 287 1024 linked_full,
    go_of_linkedTo _ _ _ _ _ 287 1024 linked_full all_blocks⟩
#check go_segment
#check sound
#check peel_tail
#print axioms all_blocks
#print axioms go_segment
#print axioms sound
#print axioms peel_tail
end FM06.Lower.C0.Chunk0Mid

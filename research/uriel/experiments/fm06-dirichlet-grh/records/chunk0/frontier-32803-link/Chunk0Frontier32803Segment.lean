import Chunk0Frontier32803Family00
import Chunk0.Prefix
import LLS.Bach2.Sound
namespace FM06.Lower.C0.Chunk0Frontier32803
open LLS.Check W03Uniform FM06.Chunk0
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
theorem join {xs ys : BlockList} (a : accepted 1024 xs) (b : accepted 1024 ys) :
    accepted 1024 (xs ++ ys) := by
  intro p hp; exact (List.mem_append.mp hp).elim (a p) (b p)
def schedule : BlockList := N216.blocks
theorem all_blocks : accepted 1024 schedule := N216.all_blocks
theorem row_count : schedule.length = 1 := by decide +kernel
theorem linked_segment : linked 10 32803 32771 schedule = true := by decide +kernel
theorem go_segment : go 1024 10 32803 2 32771 = true :=
  go_of_linked 1024 10 32803 schedule 32771 2 linked_segment all_blocks
    (by rw [row_count]; decide)
theorem sound : ∀ q, 32771 ≤ q → q < 32803 → LLS.Good2 q := by
  intro q hq hhi
  exact go_sound 1024 10 32803 (by decide) 2 32771 (by decide) go_segment q hq hhi
theorem linked_full : linkedTo 10 (2 ^ 17) 32771 32803 schedule = true := by decide +kernel
theorem peel_tail (f : Nat) : go 1024 10 (2 ^ 17) (f + 1) 32771 = true ↔
    go 1024 10 (2 ^ 17) f 32803 = true := by
  rw [← row_count]
  exact ⟨go_tail_of_linkedTo _ _ _ _ _ 32771 32803 linked_full,
    go_of_linkedTo _ _ _ _ _ 32771 32803 linked_full all_blocks⟩
#check go_segment
#check sound
#check peel_tail
#print axioms all_blocks
#print axioms go_segment
#print axioms sound
#print axioms peel_tail
end FM06.Lower.C0.Chunk0Frontier32803

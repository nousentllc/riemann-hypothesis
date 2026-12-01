import Chunk0After24580Segment
import Chunk0Frontier32803Segment

namespace FM06.Lower.C0.Chunk0Linked32803
open LLS.Check FM06.Chunk0 W03Uniform
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000

def schedule : BlockList := Chunk0After24580.schedule ++ Chunk0Frontier32803.schedule

theorem all_blocks : accepted 1024 schedule :=
  Chunk0After24580.join Chunk0After24580.all_blocks Chunk0Frontier32803.all_blocks

theorem row_count : schedule.length = 301 := by
  rw [schedule, List.length_append, Chunk0After24580.row_count, Chunk0Frontier32803.row_count]

theorem linked_segment : linked 10 32803 24580 schedule = true := by decide +kernel

theorem go_segment : go 1024 10 32803 302 24580 = true :=
  go_of_linked 1024 10 32803 schedule 24580 302 linked_segment all_blocks
    (by rw [row_count]; decide)

theorem sound : ∀ q, 24580 ≤ q → q < 32803 → LLS.Good2 q := by
  intro q hq hhi
  exact go_sound 1024 10 32803 (by decide) 302 24580 (by decide) go_segment q hq hhi

theorem peel_tail (f : Nat) :
    go 1024 10 (2 ^ 17) (f + 301) 24580 = true ↔
      go 1024 10 (2 ^ 17) f 32803 = true := by
  calc
    _ ↔ go 1024 10 (2 ^ 17) (f + 1) 32771 = true := Chunk0After24580.peel_tail (f + 1)
    _ ↔ _ := Chunk0Frontier32803.peel_tail f

#check row_count
#check go_segment
#check sound
#check peel_tail
#print axioms all_blocks
#print axioms go_segment
#print axioms sound
#print axioms peel_tail
end FM06.Lower.C0.Chunk0Linked32803

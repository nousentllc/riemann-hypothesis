import Chunk0.Good2Low
import Chunk0Segment

namespace FM06.Chunk0
open LLS.Check

theorem chunk0_iff_tail2048 :
    checkChunk 1024 10 3 (2 ^ 17) = true ↔ go 1024 10 (2 ^ 17) 129024 2048 = true := by
  rw [chunk0_iff_tail1024]
  exact FM06.Lower.C0.peel_tail 129024

theorem good2_below2048 : ∀ q, 3 ≤ q → q < 2048 → LLS.Good2 q := by
  intro q lo hi
  by_cases small : q < 1024
  · exact low_good2 q lo small
  · exact FM06.Lower.C0.sound q (Nat.le_of_not_gt small) hi

#check chunk0_iff_tail2048
#check good2_below2048
#print axioms chunk0_iff_tail2048
#print axioms good2_below2048

end FM06.Chunk0

import Chunk0Composition
import Chunk0NextSegment

namespace FM06.Chunk0
open LLS.Check

theorem chunk0_iff_tail4098 :
    checkChunk 1024 10 3 (2 ^ 17) = true ↔ go 1024 10 (2 ^ 17) 128170 4098 = true := by
  rw [chunk0_iff_tail2048]
  exact FM06.Lower.C0.Chunk0Next.peel_tail 128170

theorem good2_below4098 : ∀ q, 3 ≤ q → q < 4098 → LLS.Good2 q := by
  intro q lo hi
  by_cases small : q < 2048
  · exact good2_below2048 q lo small
  · exact FM06.Lower.C0.Chunk0Next.sound q (Nat.le_of_not_gt small) hi

#check chunk0_iff_tail4098
#check good2_below4098
#print axioms chunk0_iff_tail4098
#print axioms good2_below4098

end FM06.Chunk0

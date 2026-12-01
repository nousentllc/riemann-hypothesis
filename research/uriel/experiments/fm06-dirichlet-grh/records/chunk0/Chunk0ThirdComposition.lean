import Chunk0NextComposition
import Chunk0After4098Segment

namespace FM06.Chunk0
open LLS.Check

theorem chunk0_iff_tail8195 :
    checkChunk 1024 10 3 (2 ^ 17) = true ↔ go 1024 10 (2 ^ 17) 127392 8195 = true := by
  rw [chunk0_iff_tail4098]
  exact FM06.Lower.C0.Chunk0After4098.peel_tail 127392

theorem good2_below8195 : ∀ q, 3 ≤ q → q < 8195 → LLS.Good2 q := by
  intro q lo hi
  by_cases small : q < 4098
  · exact good2_below4098 q lo small
  · exact FM06.Lower.C0.Chunk0After4098.sound q (Nat.le_of_not_gt small) hi

#check chunk0_iff_tail8195
#check good2_below8195
#print axioms chunk0_iff_tail8195
#print axioms good2_below8195

end FM06.Chunk0

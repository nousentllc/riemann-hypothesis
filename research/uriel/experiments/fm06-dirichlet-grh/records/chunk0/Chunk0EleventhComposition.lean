import Chunk0TenthComposition
import Chunk0After98385Segment
import Chunk0DenseSegment

namespace FM06.Chunk0
open LLS.Check

theorem chunk0_iff_tail123861 :
    checkChunk 1024 10 3 (2 ^ 17) = true ↔ go 1024 10 (2 ^ 17) 124549 123861 = true := by
  rw [chunk0_iff_tail98385]
  exact FM06.Lower.C0.Chunk0After98385.peel_tail 124549

theorem good2_below123861 : ∀ q, 3 ≤ q → q < 123861 → LLS.Good2 q := by
  intro q lo hi
  by_cases small : q < 98385
  · exact good2_below98385 q lo small
  · exact FM06.Lower.C0.Chunk0After98385.sound q (Nat.le_of_not_gt small) hi

theorem chunk0_iff_tail126539 :
    checkChunk 1024 10 3 (2 ^ 17) = true ↔ go 1024 10 (2 ^ 17) 124527 126539 = true := by
  rw [chunk0_iff_tail123861]
  exact FM06.Lower.C0.Chunk0Dense.peel_tail 124527

theorem good2_below126539 : ∀ q, 3 ≤ q → q < 126539 → LLS.Good2 q := by
  intro q lo hi
  by_cases small : q < 123861
  · exact good2_below123861 q lo small
  · exact FM06.Lower.C0.Chunk0Dense.sound q (Nat.le_of_not_gt small) hi

#check chunk0_iff_tail123861
#check good2_below123861
#check chunk0_iff_tail126539
#check good2_below126539
#print axioms chunk0_iff_tail126539
#print axioms good2_below126539
end FM06.Chunk0

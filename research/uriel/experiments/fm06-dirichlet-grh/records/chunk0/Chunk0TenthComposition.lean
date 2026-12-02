import Chunk0NinthComposition
import Chunk0After65595Segment

namespace FM06.Chunk0
open LLS.Check

theorem chunk0_iff_tail98385 :
    checkChunk 1024 10 3 (2 ^ 17) = true ↔ go 1024 10 (2 ^ 17) 124786 98385 = true := by
  rw [chunk0_iff_tail65595]
  exact FM06.Lower.C0.Chunk0After65595.peel_tail 124786

theorem good2_below98385 : ∀ q, 3 ≤ q → q < 98385 → LLS.Good2 q := by
  intro q lo hi
  by_cases small : q < 65595
  · exact good2_below65595 q lo small
  · exact FM06.Lower.C0.Chunk0After65595.sound q (Nat.le_of_not_gt small) hi

#check chunk0_iff_tail98385
#check good2_below98385
#print axioms chunk0_iff_tail98385
#print axioms good2_below98385
end FM06.Chunk0

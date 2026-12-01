import Chunk0ThirdComposition
import Chunk0After8195Segment

namespace FM06.Chunk0
open LLS.Check

theorem chunk0_iff_tail10245 :
    checkChunk 1024 10 3 (2 ^ 17) = true ↔ go 1024 10 (2 ^ 17) 127150 10245 = true := by
  rw [chunk0_iff_tail8195]
  exact FM06.Lower.C0.Chunk0After8195.peel_tail 127150

theorem good2_below10245 : ∀ q, 3 ≤ q → q < 10245 → LLS.Good2 q := by
  intro q lo hi
  by_cases small : q < 8195
  · exact good2_below8195 q lo small
  · exact FM06.Lower.C0.Chunk0After8195.sound q (Nat.le_of_not_gt small) hi

#check chunk0_iff_tail10245
#check good2_below10245
#print axioms chunk0_iff_tail10245
#print axioms good2_below10245
end FM06.Chunk0

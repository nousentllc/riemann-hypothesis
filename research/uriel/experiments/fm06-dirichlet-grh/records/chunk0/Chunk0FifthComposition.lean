import Chunk0FourthComposition
import Chunk0After10245Segment

namespace FM06.Chunk0
open LLS.Check

theorem chunk0_iff_tail16389 :
    checkChunk 1024 10 3 (2 ^ 17) = true ↔ go 1024 10 (2 ^ 17) 126649 16389 = true := by
  rw [chunk0_iff_tail10245]
  exact FM06.Lower.C0.Chunk0After10245.peel_tail 126649

theorem good2_below16389 : ∀ q, 3 ≤ q → q < 16389 → LLS.Good2 q := by
  intro q lo hi
  by_cases small : q < 10245
  · exact good2_below10245 q lo small
  · exact FM06.Lower.C0.Chunk0After10245.sound q (Nat.le_of_not_gt small) hi

#check chunk0_iff_tail16389
#check good2_below16389
#print axioms chunk0_iff_tail16389
#print axioms good2_below16389
end FM06.Chunk0

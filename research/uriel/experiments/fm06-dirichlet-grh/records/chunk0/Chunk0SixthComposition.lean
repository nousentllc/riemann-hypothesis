import Chunk0FifthComposition
import Chunk0After16389Segment

namespace FM06.Chunk0
open LLS.Check

theorem chunk0_iff_tail24580 :
    checkChunk 1024 10 3 (2 ^ 17) = true ↔ go 1024 10 (2 ^ 17) 126223 24580 = true := by
  rw [chunk0_iff_tail16389]
  exact FM06.Lower.C0.Chunk0After16389.peel_tail 126223

theorem good2_below24580 : ∀ q, 3 ≤ q → q < 24580 → LLS.Good2 q := by
  intro q lo hi
  by_cases small : q < 16389
  · exact good2_below16389 q lo small
  · exact FM06.Lower.C0.Chunk0After16389.sound q (Nat.le_of_not_gt small) hi

#check chunk0_iff_tail24580
#check good2_below24580
#print axioms chunk0_iff_tail24580
#print axioms good2_below24580
end FM06.Chunk0

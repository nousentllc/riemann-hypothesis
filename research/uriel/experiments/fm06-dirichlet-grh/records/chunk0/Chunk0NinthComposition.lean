import Chunk0EighthComposition
import Chunk0After49169Segment

namespace FM06.Chunk0
open LLS.Check

theorem chunk0_iff_tail65595 :
    checkChunk 1024 10 3 (2 ^ 17) = true ↔ go 1024 10 (2 ^ 17) 125204 65595 = true := by
  rw [chunk0_iff_tail49169]
  exact FM06.Lower.C0.Chunk0After49169.peel_tail 125204

theorem good2_below65595 : ∀ q, 3 ≤ q → q < 65595 → LLS.Good2 q := by
  intro q lo hi
  by_cases small : q < 49169
  · exact good2_below49169 q lo small
  · exact FM06.Lower.C0.Chunk0After49169.sound q (Nat.le_of_not_gt small) hi

#check chunk0_iff_tail65595
#check good2_below65595
#print axioms chunk0_iff_tail65595
#print axioms good2_below65595
end FM06.Chunk0

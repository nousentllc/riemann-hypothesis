import Chunk0SixthComposition
import Chunk0Linked32803

namespace FM06.Chunk0
open LLS.Check

theorem chunk0_iff_tail32803 :
    checkChunk 1024 10 3 (2 ^ 17) = true ↔ go 1024 10 (2 ^ 17) 125922 32803 = true := by
  rw [chunk0_iff_tail24580]
  exact FM06.Lower.C0.Chunk0Linked32803.peel_tail 125922

theorem good2_below32803 : ∀ q, 3 ≤ q → q < 32803 → LLS.Good2 q := by
  intro q lo hi
  by_cases small : q < 24580
  · exact good2_below24580 q lo small
  · exact FM06.Lower.C0.Chunk0Linked32803.sound q (Nat.le_of_not_gt small) hi

#check chunk0_iff_tail32803
#check good2_below32803
#print axioms chunk0_iff_tail32803
#print axioms good2_below32803
end FM06.Chunk0

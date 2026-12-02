import Chunk0SeventhComposition
import Chunk0After32803Segment

namespace FM06.Chunk0
open LLS.Check

theorem chunk0_iff_tail49169 :
    checkChunk 1024 10 3 (2 ^ 17) = true ↔ go 1024 10 (2 ^ 17) 125502 49169 = true := by
  rw [chunk0_iff_tail32803]
  exact FM06.Lower.C0.Chunk0After32803.peel_tail 125502

theorem good2_below49169 : ∀ q, 3 ≤ q → q < 49169 → LLS.Good2 q := by
  intro q lo hi
  by_cases small : q < 32803
  · exact good2_below32803 q lo small
  · exact FM06.Lower.C0.Chunk0After32803.sound q (Nat.le_of_not_gt small) hi

#check chunk0_iff_tail49169
#check good2_below49169
#print axioms chunk0_iff_tail49169
#print axioms good2_below49169
end FM06.Chunk0

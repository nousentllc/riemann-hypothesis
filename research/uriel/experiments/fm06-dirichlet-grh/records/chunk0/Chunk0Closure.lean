import Chunk0EleventhComposition
import Chunk0After126539Segment

namespace FM06.Chunk0
open LLS.Check

theorem chunk0_checked : checkChunk 1024 10 3 (2 ^ 17) = true := by
  rw [chunk0_iff_tail126539]
  have tail := FM06.Lower.C0.Chunk0After126539.peel_tail 124490
  change go 1024 10 (2 ^ 17) (124490 + 37) 126539 = true
  rw [tail]
  rfl

theorem good2_below131072 : ∀ q, 3 ≤ q → q < 2 ^ 17 → LLS.Good2 q :=
  fun q lo hi => checkChunk_sound chunk0_checked q lo hi

#check chunk0_checked
#check good2_below131072
#print axioms chunk0_checked
#print axioms good2_below131072

end FM06.Chunk0

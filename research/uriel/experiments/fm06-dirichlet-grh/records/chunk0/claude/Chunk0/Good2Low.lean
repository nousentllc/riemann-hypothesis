import Chunk0.TailChunk
import LLS.Bach2.Sound

/-! `LLS.Good2` on `[3, 1024)` without `native_decide`, and chunk 0 conditional on its schedule from `1024`. -/

namespace FM06.Chunk0
open LLS.Check

theorem low_good2 : ∀ q, 3 ≤ q → q < 1024 → LLS.Good2 q := fun q h1 h2 =>
  blockOK_sound 1024 q (q + 1) (by decide) h1 (low_blockOK q h1 h2) q le_rfl (by omega)

theorem chunk0_good2_of_tail1024 (h : go 1024 10 (2 ^ 17) 130048 1024 = true) :
    ∀ q, 3 ≤ q → q < 2 ^ 17 → LLS.Good2 q :=
  checkChunk_sound (chunk0_iff_tail1024.mpr h)

end FM06.Chunk0

#print axioms FM06.Chunk0.low_good2
#print axioms FM06.Chunk0.chunk0_good2_of_tail1024

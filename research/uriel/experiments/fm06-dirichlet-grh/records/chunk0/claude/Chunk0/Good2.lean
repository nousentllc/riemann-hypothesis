import Chunk0.Prefix
import LLS.Bach2.Sound

/-! Connecting the chunk-0 prefix certificate to the pinned soundness theorem `LLS.Check.blockOK_sound`. -/

namespace FM06.Chunk0
open LLS.Check

/-- `LLS.Good2 q` for every `3 ≤ q < 287`, from kernel-checked `blockOK` rows. -/
theorem prefix_good2 : ∀ q, 3 ≤ q → q < 287 → LLS.Good2 q := fun q h1 h2 =>
  blockOK_sound 1024 q (q + 1) (by decide) h1 (prefix_blockOK q h1 h2) q le_rfl (by omega)

/-- The original chunk-0 conclusion, conditional only on the tail from `287`. -/
theorem chunk0_good2_of_tail (h : go 1024 10 (2 ^ 17) 130785 287 = true) :
    ∀ q, 3 ≤ q → q < 2 ^ 17 → LLS.Good2 q :=
  checkChunk_sound (chunk0_iff_tail.mpr h)

end FM06.Chunk0

#print axioms FM06.Chunk0.prefix_good2
#print axioms FM06.Chunk0.chunk0_good2_of_tail

import Chunk0.Good2

open LLS.Check
open FM06.Chunk0

example : ∀ q, 3 ≤ q → q < 287 → blockOK 1024 q (q + 1) = true := prefix_blockOK
example : ∀ q, 3 ≤ q → q < 287 → LLS.Good2 q := prefix_good2
example : go 1024 10 287 285 3 = true := go_prefix
example : go 1024 10 287 284 3 = false := go_prefix_neg
example : checkChunk 1024 10 3 287 = false := checkChunk_clipped_false
example : checkChunk 1024 10 3 (2 ^ 17) = true ↔ go 1024 10 (2 ^ 17) 130785 287 = true :=
  chunk0_iff_tail
example (h : go 1024 10 (2 ^ 17) 130785 287 = true) :
    ∀ q, 3 ≤ q → q < 2 ^ 17 → LLS.Good2 q := chunk0_good2_of_tail h

#print axioms prefix_blockOK
#print axioms prefix_accepted
#print axioms prefix_linked
#print axioms prefix_good2
#print axioms go_prefix
#print axioms go_prefix_neg
#print axioms checkChunk_clipped_false
#print axioms chunk0_iff_tail
#print axioms chunk0_good2_of_tail

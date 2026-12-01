import Chunk0.TailCheck

namespace FM06.Chunk0.Tail
open LLS.Check FM06.Chunk0

theorem r487 : blockS 487 488 = true := by decide +kernel
theorem r488 : blockS 488 489 = true := by decide +kernel
theorem r489 : blockS 489 490 = true := by decide +kernel
theorem r490 : blockS 490 491 = true := by decide +kernel
theorem r491 : blockS 491 492 = true := by decide +kernel
theorem r492 : blockS 492 493 = true := by decide +kernel
theorem r493 : blockS 493 494 = true := by decide +kernel
theorem r494 : blockS 494 495 = true := by decide +kernel
theorem r495 : blockS 495 496 = true := by decide +kernel
theorem r496 : blockS 496 497 = true := by decide +kernel
theorem r497 : blockS 497 498 = true := by decide +kernel
theorem r498 : blockS 498 499 = true := by decide +kernel
theorem r499 : blockS 499 500 = true := by decide +kernel
theorem r500 : blockS 500 501 = true := by decide +kernel
theorem r501 : blockS 501 502 = true := by decide +kernel
theorem r502 : blockS 502 503 = true := by decide +kernel
theorem r503 : blockS 503 504 = true := by decide +kernel
theorem r504 : blockS 504 505 = true := by decide +kernel
theorem r505 : blockS 505 506 = true := by decide +kernel
theorem r506 : blockS 506 507 = true := by decide +kernel
theorem r507 : blockS 507 508 = true := by decide +kernel
theorem r508 : blockS 508 509 = true := by decide +kernel
theorem r509 : blockS 509 510 = true := by decide +kernel
theorem r510 : blockS 510 511 = true := by decide +kernel
theorem r511 : blockS 511 512 = true := by decide +kernel

theorem seg8 : allQ (fun q => blockS q (q + 1)) 487 25 = true := by
  simp only [allQ, Nat.reduceAdd, r487, r488, r489, r490, r491, r492, r493, r494, r495, r496, r497, r498, r499, r500, r501, r502, r503, r504, r505, r506, r507, r508, r509, r510, r511, Bool.and_true]

end FM06.Chunk0.Tail

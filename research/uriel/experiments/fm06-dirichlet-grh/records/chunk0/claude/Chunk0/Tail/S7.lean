import Chunk0.TailCheck

namespace FM06.Chunk0.Tail
open LLS.Check FM06.Chunk0

theorem r462 : blockS 462 463 = true := by decide +kernel
theorem r463 : blockS 463 464 = true := by decide +kernel
theorem r464 : blockS 464 465 = true := by decide +kernel
theorem r465 : blockS 465 466 = true := by decide +kernel
theorem r466 : blockS 466 467 = true := by decide +kernel
theorem r467 : blockS 467 468 = true := by decide +kernel
theorem r468 : blockS 468 469 = true := by decide +kernel
theorem r469 : blockS 469 470 = true := by decide +kernel
theorem r470 : blockS 470 471 = true := by decide +kernel
theorem r471 : blockS 471 472 = true := by decide +kernel
theorem r472 : blockS 472 473 = true := by decide +kernel
theorem r473 : blockS 473 474 = true := by decide +kernel
theorem r474 : blockS 474 475 = true := by decide +kernel
theorem r475 : blockS 475 476 = true := by decide +kernel
theorem r476 : blockS 476 477 = true := by decide +kernel
theorem r477 : blockS 477 478 = true := by decide +kernel
theorem r478 : blockS 478 479 = true := by decide +kernel
theorem r479 : blockS 479 480 = true := by decide +kernel
theorem r480 : blockS 480 481 = true := by decide +kernel
theorem r481 : blockS 481 482 = true := by decide +kernel
theorem r482 : blockS 482 483 = true := by decide +kernel
theorem r483 : blockS 483 484 = true := by decide +kernel
theorem r484 : blockS 484 485 = true := by decide +kernel
theorem r485 : blockS 485 486 = true := by decide +kernel
theorem r486 : blockS 486 487 = true := by decide +kernel

theorem seg7 : allQ (fun q => blockS q (q + 1)) 462 25 = true := by
  simp only [allQ, Nat.reduceAdd, r462, r463, r464, r465, r466, r467, r468, r469, r470, r471, r472, r473, r474, r475, r476, r477, r478, r479, r480, r481, r482, r483, r484, r485, r486, Bool.and_true]

end FM06.Chunk0.Tail

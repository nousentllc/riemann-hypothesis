import Chunk0.TailCheck

namespace FM06.Chunk0.Tail
open LLS.Check FM06.Chunk0

theorem r437 : blockS 437 438 = true := by decide +kernel
theorem r438 : blockS 438 439 = true := by decide +kernel
theorem r439 : blockS 439 440 = true := by decide +kernel
theorem r440 : blockS 440 441 = true := by decide +kernel
theorem r441 : blockS 441 442 = true := by decide +kernel
theorem r442 : blockS 442 443 = true := by decide +kernel
theorem r443 : blockS 443 444 = true := by decide +kernel
theorem r444 : blockS 444 445 = true := by decide +kernel
theorem r445 : blockS 445 446 = true := by decide +kernel
theorem r446 : blockS 446 447 = true := by decide +kernel
theorem r447 : blockS 447 448 = true := by decide +kernel
theorem r448 : blockS 448 449 = true := by decide +kernel
theorem r449 : blockS 449 450 = true := by decide +kernel
theorem r450 : blockS 450 451 = true := by decide +kernel
theorem r451 : blockS 451 452 = true := by decide +kernel
theorem r452 : blockS 452 453 = true := by decide +kernel
theorem r453 : blockS 453 454 = true := by decide +kernel
theorem r454 : blockS 454 455 = true := by decide +kernel
theorem r455 : blockS 455 456 = true := by decide +kernel
theorem r456 : blockS 456 457 = true := by decide +kernel
theorem r457 : blockS 457 458 = true := by decide +kernel
theorem r458 : blockS 458 459 = true := by decide +kernel
theorem r459 : blockS 459 460 = true := by decide +kernel
theorem r460 : blockS 460 461 = true := by decide +kernel
theorem r461 : blockS 461 462 = true := by decide +kernel

theorem seg6 : allQ (fun q => blockS q (q + 1)) 437 25 = true := by
  simp only [allQ, Nat.reduceAdd, r437, r438, r439, r440, r441, r442, r443, r444, r445, r446, r447, r448, r449, r450, r451, r452, r453, r454, r455, r456, r457, r458, r459, r460, r461, Bool.and_true]

end FM06.Chunk0.Tail

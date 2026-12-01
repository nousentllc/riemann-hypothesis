import Chunk0.TailCheck

namespace FM06.Chunk0.Tail
open LLS.Check FM06.Chunk0

theorem r512 : blockS 512 513 = true := by decide +kernel
theorem r513 : blockS 513 514 = true := by decide +kernel
theorem r514 : blockS 514 515 = true := by decide +kernel
theorem r515 : blockS 515 516 = true := by decide +kernel
theorem r516 : blockS 516 517 = true := by decide +kernel
theorem r517 : blockS 517 518 = true := by decide +kernel
theorem r518 : blockS 518 519 = true := by decide +kernel
theorem r519 : blockS 519 520 = true := by decide +kernel
theorem r520 : blockS 520 521 = true := by decide +kernel
theorem r521 : blockS 521 522 = true := by decide +kernel
theorem r522 : blockS 522 523 = true := by decide +kernel
theorem r523 : blockS 523 524 = true := by decide +kernel
theorem r524 : blockS 524 525 = true := by decide +kernel
theorem r525 : blockS 525 526 = true := by decide +kernel
theorem r526 : blockS 526 527 = true := by decide +kernel
theorem r527 : blockS 527 528 = true := by decide +kernel
theorem r528 : blockS 528 529 = true := by decide +kernel
theorem r529 : blockS 529 530 = true := by decide +kernel
theorem r530 : blockS 530 531 = true := by decide +kernel
theorem r531 : blockS 531 532 = true := by decide +kernel
theorem r532 : blockS 532 533 = true := by decide +kernel
theorem r533 : blockS 533 534 = true := by decide +kernel
theorem r534 : blockS 534 535 = true := by decide +kernel
theorem r535 : blockS 535 536 = true := by decide +kernel
theorem r536 : blockS 536 537 = true := by decide +kernel

theorem seg9 : allQ (fun q => blockS q (q + 1)) 512 25 = true := by
  simp only [allQ, Nat.reduceAdd, r512, r513, r514, r515, r516, r517, r518, r519, r520, r521, r522, r523, r524, r525, r526, r527, r528, r529, r530, r531, r532, r533, r534, r535, r536, Bool.and_true]

end FM06.Chunk0.Tail

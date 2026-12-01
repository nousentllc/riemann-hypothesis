import Chunk0.TailCheck

namespace FM06.Chunk0.Tail
open LLS.Check FM06.Chunk0

theorem r587 : blockS 587 588 = true := by decide +kernel
theorem r588 : blockS 588 589 = true := by decide +kernel
theorem r589 : blockS 589 590 = true := by decide +kernel
theorem r590 : blockS 590 591 = true := by decide +kernel
theorem r591 : blockS 591 592 = true := by decide +kernel
theorem r592 : blockS 592 593 = true := by decide +kernel
theorem r593 : blockS 593 594 = true := by decide +kernel
theorem r594 : blockS 594 595 = true := by decide +kernel
theorem r595 : blockS 595 596 = true := by decide +kernel
theorem r596 : blockS 596 597 = true := by decide +kernel
theorem r597 : blockS 597 598 = true := by decide +kernel
theorem r598 : blockS 598 599 = true := by decide +kernel
theorem r599 : blockS 599 600 = true := by decide +kernel
theorem r600 : blockS 600 601 = true := by decide +kernel
theorem r601 : blockS 601 602 = true := by decide +kernel
theorem r602 : blockS 602 603 = true := by decide +kernel
theorem r603 : blockS 603 604 = true := by decide +kernel
theorem r604 : blockS 604 605 = true := by decide +kernel
theorem r605 : blockS 605 606 = true := by decide +kernel
theorem r606 : blockS 606 607 = true := by decide +kernel
theorem r607 : blockS 607 608 = true := by decide +kernel
theorem r608 : blockS 608 609 = true := by decide +kernel
theorem r609 : blockS 609 610 = true := by decide +kernel
theorem r610 : blockS 610 611 = true := by decide +kernel
theorem r611 : blockS 611 612 = true := by decide +kernel

theorem seg12 : allQ (fun q => blockS q (q + 1)) 587 25 = true := by
  simp only [allQ, Nat.reduceAdd, r587, r588, r589, r590, r591, r592, r593, r594, r595, r596, r597, r598, r599, r600, r601, r602, r603, r604, r605, r606, r607, r608, r609, r610, r611, Bool.and_true]

end FM06.Chunk0.Tail

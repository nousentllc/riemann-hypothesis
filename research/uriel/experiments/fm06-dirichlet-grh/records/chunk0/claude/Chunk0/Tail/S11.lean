import Chunk0.TailCheck

namespace FM06.Chunk0.Tail
open LLS.Check FM06.Chunk0

theorem r562 : blockS 562 563 = true := by decide +kernel
theorem r563 : blockS 563 564 = true := by decide +kernel
theorem r564 : blockS 564 565 = true := by decide +kernel
theorem r565 : blockS 565 566 = true := by decide +kernel
theorem r566 : blockS 566 567 = true := by decide +kernel
theorem r567 : blockS 567 568 = true := by decide +kernel
theorem r568 : blockS 568 569 = true := by decide +kernel
theorem r569 : blockS 569 570 = true := by decide +kernel
theorem r570 : blockS 570 571 = true := by decide +kernel
theorem r571 : blockS 571 572 = true := by decide +kernel
theorem r572 : blockS 572 573 = true := by decide +kernel
theorem r573 : blockS 573 574 = true := by decide +kernel
theorem r574 : blockS 574 575 = true := by decide +kernel
theorem r575 : blockS 575 576 = true := by decide +kernel
theorem r576 : blockS 576 577 = true := by decide +kernel
theorem r577 : blockS 577 578 = true := by decide +kernel
theorem r578 : blockS 578 579 = true := by decide +kernel
theorem r579 : blockS 579 580 = true := by decide +kernel
theorem r580 : blockS 580 581 = true := by decide +kernel
theorem r581 : blockS 581 582 = true := by decide +kernel
theorem r582 : blockS 582 583 = true := by decide +kernel
theorem r583 : blockS 583 584 = true := by decide +kernel
theorem r584 : blockS 584 585 = true := by decide +kernel
theorem r585 : blockS 585 586 = true := by decide +kernel
theorem r586 : blockS 586 587 = true := by decide +kernel

theorem seg11 : allQ (fun q => blockS q (q + 1)) 562 25 = true := by
  simp only [allQ, Nat.reduceAdd, r562, r563, r564, r565, r566, r567, r568, r569, r570, r571, r572, r573, r574, r575, r576, r577, r578, r579, r580, r581, r582, r583, r584, r585, r586, Bool.and_true]

end FM06.Chunk0.Tail

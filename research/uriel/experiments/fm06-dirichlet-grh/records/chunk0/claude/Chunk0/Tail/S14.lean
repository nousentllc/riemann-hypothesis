import Chunk0.TailCheck

namespace FM06.Chunk0.Tail
open LLS.Check FM06.Chunk0

theorem r637 : blockS 637 638 = true := by decide +kernel
theorem r638 : blockS 638 639 = true := by decide +kernel
theorem r639 : blockS 639 640 = true := by decide +kernel
theorem r640 : blockS 640 641 = true := by decide +kernel
theorem r641 : blockS 641 642 = true := by decide +kernel
theorem r642 : blockS 642 643 = true := by decide +kernel
theorem r643 : blockS 643 644 = true := by decide +kernel
theorem r644 : blockS 644 645 = true := by decide +kernel
theorem r645 : blockS 645 646 = true := by decide +kernel
theorem r646 : blockS 646 647 = true := by decide +kernel
theorem r647 : blockS 647 648 = true := by decide +kernel
theorem r648 : blockS 648 649 = true := by decide +kernel
theorem r649 : blockS 649 650 = true := by decide +kernel
theorem r650 : blockS 650 651 = true := by decide +kernel
theorem r651 : blockS 651 652 = true := by decide +kernel
theorem r652 : blockS 652 653 = true := by decide +kernel
theorem r653 : blockS 653 654 = true := by decide +kernel
theorem r654 : blockS 654 655 = true := by decide +kernel
theorem r655 : blockS 655 656 = true := by decide +kernel
theorem r656 : blockS 656 657 = true := by decide +kernel
theorem r657 : blockS 657 658 = true := by decide +kernel
theorem r658 : blockS 658 659 = true := by decide +kernel
theorem r659 : blockS 659 660 = true := by decide +kernel
theorem r660 : blockS 660 661 = true := by decide +kernel
theorem r661 : blockS 661 662 = true := by decide +kernel

theorem seg14 : allQ (fun q => blockS q (q + 1)) 637 25 = true := by
  simp only [allQ, Nat.reduceAdd, r637, r638, r639, r640, r641, r642, r643, r644, r645, r646, r647, r648, r649, r650, r651, r652, r653, r654, r655, r656, r657, r658, r659, r660, r661, Bool.and_true]

end FM06.Chunk0.Tail

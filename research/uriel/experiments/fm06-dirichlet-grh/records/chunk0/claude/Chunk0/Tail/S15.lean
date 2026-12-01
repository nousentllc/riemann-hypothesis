import Chunk0.TailCheck

namespace FM06.Chunk0.Tail
open LLS.Check FM06.Chunk0

theorem r662 : blockS 662 663 = true := by decide +kernel
theorem r663 : blockS 663 664 = true := by decide +kernel
theorem r664 : blockS 664 665 = true := by decide +kernel
theorem r665 : blockS 665 666 = true := by decide +kernel
theorem r666 : blockS 666 667 = true := by decide +kernel
theorem r667 : blockS 667 668 = true := by decide +kernel
theorem r668 : blockS 668 669 = true := by decide +kernel
theorem r669 : blockS 669 670 = true := by decide +kernel
theorem r670 : blockS 670 671 = true := by decide +kernel
theorem r671 : blockS 671 672 = true := by decide +kernel
theorem r672 : blockS 672 673 = true := by decide +kernel
theorem r673 : blockS 673 674 = true := by decide +kernel
theorem r674 : blockS 674 675 = true := by decide +kernel
theorem r675 : blockS 675 676 = true := by decide +kernel
theorem r676 : blockS 676 677 = true := by decide +kernel
theorem r677 : blockS 677 678 = true := by decide +kernel
theorem r678 : blockS 678 679 = true := by decide +kernel
theorem r679 : blockS 679 680 = true := by decide +kernel
theorem r680 : blockS 680 681 = true := by decide +kernel
theorem r681 : blockS 681 682 = true := by decide +kernel
theorem r682 : blockS 682 683 = true := by decide +kernel
theorem r683 : blockS 683 684 = true := by decide +kernel
theorem r684 : blockS 684 685 = true := by decide +kernel
theorem r685 : blockS 685 686 = true := by decide +kernel
theorem r686 : blockS 686 687 = true := by decide +kernel

theorem seg15 : allQ (fun q => blockS q (q + 1)) 662 25 = true := by
  simp only [allQ, Nat.reduceAdd, r662, r663, r664, r665, r666, r667, r668, r669, r670, r671, r672, r673, r674, r675, r676, r677, r678, r679, r680, r681, r682, r683, r684, r685, r686, Bool.and_true]

end FM06.Chunk0.Tail

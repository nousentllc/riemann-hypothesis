import Chunk0.TailCheck

namespace FM06.Chunk0.Tail
open LLS.Check FM06.Chunk0

theorem r737 : blockS 737 738 = true := by decide +kernel
theorem r738 : blockS 738 739 = true := by decide +kernel
theorem r739 : blockS 739 740 = true := by decide +kernel
theorem r740 : blockS 740 741 = true := by decide +kernel
theorem r741 : blockS 741 742 = true := by decide +kernel
theorem r742 : blockS 742 743 = true := by decide +kernel
theorem r743 : blockS 743 744 = true := by decide +kernel
theorem r744 : blockS 744 745 = true := by decide +kernel
theorem r745 : blockS 745 746 = true := by decide +kernel
theorem r746 : blockS 746 747 = true := by decide +kernel
theorem r747 : blockS 747 748 = true := by decide +kernel
theorem r748 : blockS 748 749 = true := by decide +kernel
theorem r749 : blockS 749 750 = true := by decide +kernel
theorem r750 : blockS 750 751 = true := by decide +kernel
theorem r751 : blockS 751 752 = true := by decide +kernel
theorem r752 : blockS 752 753 = true := by decide +kernel
theorem r753 : blockS 753 754 = true := by decide +kernel
theorem r754 : blockS 754 755 = true := by decide +kernel
theorem r755 : blockS 755 756 = true := by decide +kernel
theorem r756 : blockS 756 757 = true := by decide +kernel
theorem r757 : blockS 757 758 = true := by decide +kernel
theorem r758 : blockS 758 759 = true := by decide +kernel
theorem r759 : blockS 759 760 = true := by decide +kernel
theorem r760 : blockS 760 761 = true := by decide +kernel
theorem r761 : blockS 761 762 = true := by decide +kernel

theorem seg18 : allQ (fun q => blockS q (q + 1)) 737 25 = true := by
  simp only [allQ, Nat.reduceAdd, r737, r738, r739, r740, r741, r742, r743, r744, r745, r746, r747, r748, r749, r750, r751, r752, r753, r754, r755, r756, r757, r758, r759, r760, r761, Bool.and_true]

end FM06.Chunk0.Tail

import Chunk0.TailCheck

namespace FM06.Chunk0.Tail
open LLS.Check FM06.Chunk0

theorem r762 : blockS 762 763 = true := by decide +kernel
theorem r763 : blockS 763 764 = true := by decide +kernel
theorem r764 : blockS 764 765 = true := by decide +kernel
theorem r765 : blockS 765 766 = true := by decide +kernel
theorem r766 : blockS 766 767 = true := by decide +kernel
theorem r767 : blockS 767 768 = true := by decide +kernel
theorem r768 : blockS 768 769 = true := by decide +kernel
theorem r769 : blockS 769 770 = true := by decide +kernel
theorem r770 : blockS 770 771 = true := by decide +kernel
theorem r771 : blockS 771 772 = true := by decide +kernel
theorem r772 : blockS 772 773 = true := by decide +kernel
theorem r773 : blockS 773 774 = true := by decide +kernel
theorem r774 : blockS 774 775 = true := by decide +kernel
theorem r775 : blockS 775 776 = true := by decide +kernel
theorem r776 : blockS 776 777 = true := by decide +kernel
theorem r777 : blockS 777 778 = true := by decide +kernel
theorem r778 : blockS 778 779 = true := by decide +kernel
theorem r779 : blockS 779 780 = true := by decide +kernel
theorem r780 : blockS 780 781 = true := by decide +kernel
theorem r781 : blockS 781 782 = true := by decide +kernel
theorem r782 : blockS 782 783 = true := by decide +kernel
theorem r783 : blockS 783 784 = true := by decide +kernel
theorem r784 : blockS 784 785 = true := by decide +kernel
theorem r785 : blockS 785 786 = true := by decide +kernel
theorem r786 : blockS 786 787 = true := by decide +kernel

theorem seg19 : allQ (fun q => blockS q (q + 1)) 762 25 = true := by
  simp only [allQ, Nat.reduceAdd, r762, r763, r764, r765, r766, r767, r768, r769, r770, r771, r772, r773, r774, r775, r776, r777, r778, r779, r780, r781, r782, r783, r784, r785, r786, Bool.and_true]

end FM06.Chunk0.Tail

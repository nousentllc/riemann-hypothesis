import Chunk0.TailCheck

namespace FM06.Chunk0.Tail
open LLS.Check FM06.Chunk0

theorem r812 : blockS 812 813 = true := by decide +kernel
theorem r813 : blockS 813 814 = true := by decide +kernel
theorem r814 : blockS 814 815 = true := by decide +kernel
theorem r815 : blockS 815 816 = true := by decide +kernel
theorem r816 : blockS 816 817 = true := by decide +kernel
theorem r817 : blockS 817 818 = true := by decide +kernel
theorem r818 : blockS 818 819 = true := by decide +kernel
theorem r819 : blockS 819 820 = true := by decide +kernel
theorem r820 : blockS 820 821 = true := by decide +kernel
theorem r821 : blockS 821 822 = true := by decide +kernel
theorem r822 : blockS 822 823 = true := by decide +kernel
theorem r823 : blockS 823 824 = true := by decide +kernel
theorem r824 : blockS 824 825 = true := by decide +kernel
theorem r825 : blockS 825 826 = true := by decide +kernel
theorem r826 : blockS 826 827 = true := by decide +kernel
theorem r827 : blockS 827 828 = true := by decide +kernel
theorem r828 : blockS 828 829 = true := by decide +kernel
theorem r829 : blockS 829 830 = true := by decide +kernel
theorem r830 : blockS 830 831 = true := by decide +kernel
theorem r831 : blockS 831 832 = true := by decide +kernel
theorem r832 : blockS 832 833 = true := by decide +kernel
theorem r833 : blockS 833 834 = true := by decide +kernel
theorem r834 : blockS 834 835 = true := by decide +kernel
theorem r835 : blockS 835 836 = true := by decide +kernel
theorem r836 : blockS 836 837 = true := by decide +kernel

theorem seg21 : allQ (fun q => blockS q (q + 1)) 812 25 = true := by
  simp only [allQ, Nat.reduceAdd, r812, r813, r814, r815, r816, r817, r818, r819, r820, r821, r822, r823, r824, r825, r826, r827, r828, r829, r830, r831, r832, r833, r834, r835, r836, Bool.and_true]

end FM06.Chunk0.Tail

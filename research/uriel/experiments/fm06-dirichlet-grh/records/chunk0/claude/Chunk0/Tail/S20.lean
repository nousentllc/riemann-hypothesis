import Chunk0.TailCheck

namespace FM06.Chunk0.Tail
open LLS.Check FM06.Chunk0

theorem r787 : blockS 787 788 = true := by decide +kernel
theorem r788 : blockS 788 789 = true := by decide +kernel
theorem r789 : blockS 789 790 = true := by decide +kernel
theorem r790 : blockS 790 791 = true := by decide +kernel
theorem r791 : blockS 791 792 = true := by decide +kernel
theorem r792 : blockS 792 793 = true := by decide +kernel
theorem r793 : blockS 793 794 = true := by decide +kernel
theorem r794 : blockS 794 795 = true := by decide +kernel
theorem r795 : blockS 795 796 = true := by decide +kernel
theorem r796 : blockS 796 797 = true := by decide +kernel
theorem r797 : blockS 797 798 = true := by decide +kernel
theorem r798 : blockS 798 799 = true := by decide +kernel
theorem r799 : blockS 799 800 = true := by decide +kernel
theorem r800 : blockS 800 801 = true := by decide +kernel
theorem r801 : blockS 801 802 = true := by decide +kernel
theorem r802 : blockS 802 803 = true := by decide +kernel
theorem r803 : blockS 803 804 = true := by decide +kernel
theorem r804 : blockS 804 805 = true := by decide +kernel
theorem r805 : blockS 805 806 = true := by decide +kernel
theorem r806 : blockS 806 807 = true := by decide +kernel
theorem r807 : blockS 807 808 = true := by decide +kernel
theorem r808 : blockS 808 809 = true := by decide +kernel
theorem r809 : blockS 809 810 = true := by decide +kernel
theorem r810 : blockS 810 811 = true := by decide +kernel
theorem r811 : blockS 811 812 = true := by decide +kernel

theorem seg20 : allQ (fun q => blockS q (q + 1)) 787 25 = true := by
  simp only [allQ, Nat.reduceAdd, r787, r788, r789, r790, r791, r792, r793, r794, r795, r796, r797, r798, r799, r800, r801, r802, r803, r804, r805, r806, r807, r808, r809, r810, r811, Bool.and_true]

end FM06.Chunk0.Tail

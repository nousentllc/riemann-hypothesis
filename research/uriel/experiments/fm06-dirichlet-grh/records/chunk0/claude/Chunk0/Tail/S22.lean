import Chunk0.TailCheck

namespace FM06.Chunk0.Tail
open LLS.Check FM06.Chunk0

theorem r837 : blockS 837 838 = true := by decide +kernel
theorem r838 : blockS 838 839 = true := by decide +kernel
theorem r839 : blockS 839 840 = true := by decide +kernel
theorem r840 : blockS 840 841 = true := by decide +kernel
theorem r841 : blockS 841 842 = true := by decide +kernel
theorem r842 : blockS 842 843 = true := by decide +kernel
theorem r843 : blockS 843 844 = true := by decide +kernel
theorem r844 : blockS 844 845 = true := by decide +kernel
theorem r845 : blockS 845 846 = true := by decide +kernel
theorem r846 : blockS 846 847 = true := by decide +kernel
theorem r847 : blockS 847 848 = true := by decide +kernel
theorem r848 : blockS 848 849 = true := by decide +kernel
theorem r849 : blockS 849 850 = true := by decide +kernel
theorem r850 : blockS 850 851 = true := by decide +kernel
theorem r851 : blockS 851 852 = true := by decide +kernel
theorem r852 : blockS 852 853 = true := by decide +kernel
theorem r853 : blockS 853 854 = true := by decide +kernel
theorem r854 : blockS 854 855 = true := by decide +kernel
theorem r855 : blockS 855 856 = true := by decide +kernel
theorem r856 : blockS 856 857 = true := by decide +kernel
theorem r857 : blockS 857 858 = true := by decide +kernel
theorem r858 : blockS 858 859 = true := by decide +kernel
theorem r859 : blockS 859 860 = true := by decide +kernel
theorem r860 : blockS 860 861 = true := by decide +kernel
theorem r861 : blockS 861 862 = true := by decide +kernel

theorem seg22 : allQ (fun q => blockS q (q + 1)) 837 25 = true := by
  simp only [allQ, Nat.reduceAdd, r837, r838, r839, r840, r841, r842, r843, r844, r845, r846, r847, r848, r849, r850, r851, r852, r853, r854, r855, r856, r857, r858, r859, r860, r861, Bool.and_true]

end FM06.Chunk0.Tail

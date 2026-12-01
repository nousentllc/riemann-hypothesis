import Chunk0.TailCheck

namespace FM06.Chunk0.Tail
open LLS.Check FM06.Chunk0

theorem r887 : blockS 887 888 = true := by decide +kernel
theorem r888 : blockS 888 889 = true := by decide +kernel
theorem r889 : blockS 889 890 = true := by decide +kernel
theorem r890 : blockS 890 891 = true := by decide +kernel
theorem r891 : blockS 891 892 = true := by decide +kernel
theorem r892 : blockS 892 893 = true := by decide +kernel
theorem r893 : blockS 893 894 = true := by decide +kernel
theorem r894 : blockS 894 895 = true := by decide +kernel
theorem r895 : blockS 895 896 = true := by decide +kernel
theorem r896 : blockS 896 897 = true := by decide +kernel
theorem r897 : blockS 897 898 = true := by decide +kernel
theorem r898 : blockS 898 899 = true := by decide +kernel
theorem r899 : blockS 899 900 = true := by decide +kernel
theorem r900 : blockS 900 901 = true := by decide +kernel
theorem r901 : blockS 901 902 = true := by decide +kernel
theorem r902 : blockS 902 903 = true := by decide +kernel
theorem r903 : blockS 903 904 = true := by decide +kernel
theorem r904 : blockS 904 905 = true := by decide +kernel
theorem r905 : blockS 905 906 = true := by decide +kernel
theorem r906 : blockS 906 907 = true := by decide +kernel
theorem r907 : blockS 907 908 = true := by decide +kernel
theorem r908 : blockS 908 909 = true := by decide +kernel
theorem r909 : blockS 909 910 = true := by decide +kernel
theorem r910 : blockS 910 911 = true := by decide +kernel
theorem r911 : blockS 911 912 = true := by decide +kernel

theorem seg24 : allQ (fun q => blockS q (q + 1)) 887 25 = true := by
  simp only [allQ, Nat.reduceAdd, r887, r888, r889, r890, r891, r892, r893, r894, r895, r896, r897, r898, r899, r900, r901, r902, r903, r904, r905, r906, r907, r908, r909, r910, r911, Bool.and_true]

end FM06.Chunk0.Tail

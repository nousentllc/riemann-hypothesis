import Chunk0.TailCheck

namespace FM06.Chunk0.Tail
open LLS.Check FM06.Chunk0

theorem r862 : blockS 862 863 = true := by decide +kernel
theorem r863 : blockS 863 864 = true := by decide +kernel
theorem r864 : blockS 864 865 = true := by decide +kernel
theorem r865 : blockS 865 866 = true := by decide +kernel
theorem r866 : blockS 866 867 = true := by decide +kernel
theorem r867 : blockS 867 868 = true := by decide +kernel
theorem r868 : blockS 868 869 = true := by decide +kernel
theorem r869 : blockS 869 870 = true := by decide +kernel
theorem r870 : blockS 870 871 = true := by decide +kernel
theorem r871 : blockS 871 872 = true := by decide +kernel
theorem r872 : blockS 872 873 = true := by decide +kernel
theorem r873 : blockS 873 874 = true := by decide +kernel
theorem r874 : blockS 874 875 = true := by decide +kernel
theorem r875 : blockS 875 876 = true := by decide +kernel
theorem r876 : blockS 876 877 = true := by decide +kernel
theorem r877 : blockS 877 878 = true := by decide +kernel
theorem r878 : blockS 878 879 = true := by decide +kernel
theorem r879 : blockS 879 880 = true := by decide +kernel
theorem r880 : blockS 880 881 = true := by decide +kernel
theorem r881 : blockS 881 882 = true := by decide +kernel
theorem r882 : blockS 882 883 = true := by decide +kernel
theorem r883 : blockS 883 884 = true := by decide +kernel
theorem r884 : blockS 884 885 = true := by decide +kernel
theorem r885 : blockS 885 886 = true := by decide +kernel
theorem r886 : blockS 886 887 = true := by decide +kernel

theorem seg23 : allQ (fun q => blockS q (q + 1)) 862 25 = true := by
  simp only [allQ, Nat.reduceAdd, r862, r863, r864, r865, r866, r867, r868, r869, r870, r871, r872, r873, r874, r875, r876, r877, r878, r879, r880, r881, r882, r883, r884, r885, r886, Bool.and_true]

end FM06.Chunk0.Tail

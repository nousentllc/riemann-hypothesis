import Chunk0.TailCheck

namespace FM06.Chunk0.Tail
open LLS.Check FM06.Chunk0

theorem r912 : blockS 912 913 = true := by decide +kernel
theorem r913 : blockS 913 914 = true := by decide +kernel
theorem r914 : blockS 914 915 = true := by decide +kernel
theorem r915 : blockS 915 916 = true := by decide +kernel
theorem r916 : blockS 916 917 = true := by decide +kernel
theorem r917 : blockS 917 918 = true := by decide +kernel
theorem r918 : blockS 918 919 = true := by decide +kernel
theorem r919 : blockS 919 920 = true := by decide +kernel
theorem r920 : blockS 920 921 = true := by decide +kernel
theorem r921 : blockS 921 922 = true := by decide +kernel
theorem r922 : blockS 922 923 = true := by decide +kernel
theorem r923 : blockS 923 924 = true := by decide +kernel
theorem r924 : blockS 924 925 = true := by decide +kernel
theorem r925 : blockS 925 926 = true := by decide +kernel
theorem r926 : blockS 926 927 = true := by decide +kernel
theorem r927 : blockS 927 928 = true := by decide +kernel
theorem r928 : blockS 928 929 = true := by decide +kernel
theorem r929 : blockS 929 930 = true := by decide +kernel
theorem r930 : blockS 930 931 = true := by decide +kernel
theorem r931 : blockS 931 932 = true := by decide +kernel
theorem r932 : blockS 932 933 = true := by decide +kernel
theorem r933 : blockS 933 934 = true := by decide +kernel
theorem r934 : blockS 934 935 = true := by decide +kernel
theorem r935 : blockS 935 936 = true := by decide +kernel
theorem r936 : blockS 936 937 = true := by decide +kernel

theorem seg25 : allQ (fun q => blockS q (q + 1)) 912 25 = true := by
  simp only [allQ, Nat.reduceAdd, r912, r913, r914, r915, r916, r917, r918, r919, r920, r921, r922, r923, r924, r925, r926, r927, r928, r929, r930, r931, r932, r933, r934, r935, r936, Bool.and_true]

end FM06.Chunk0.Tail

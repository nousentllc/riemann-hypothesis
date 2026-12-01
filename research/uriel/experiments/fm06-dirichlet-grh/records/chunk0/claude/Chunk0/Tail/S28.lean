import Chunk0.TailCheck

namespace FM06.Chunk0.Tail
open LLS.Check FM06.Chunk0

theorem r987 : blockS 987 988 = true := by decide +kernel
theorem r988 : blockS 988 989 = true := by decide +kernel
theorem r989 : blockS 989 990 = true := by decide +kernel
theorem r990 : blockS 990 991 = true := by decide +kernel
theorem r991 : blockS 991 992 = true := by decide +kernel
theorem r992 : blockS 992 993 = true := by decide +kernel
theorem r993 : blockS 993 994 = true := by decide +kernel
theorem r994 : blockS 994 995 = true := by decide +kernel
theorem r995 : blockS 995 996 = true := by decide +kernel
theorem r996 : blockS 996 997 = true := by decide +kernel
theorem r997 : blockS 997 998 = true := by decide +kernel
theorem r998 : blockS 998 999 = true := by decide +kernel
theorem r999 : blockS 999 1000 = true := by decide +kernel
theorem r1000 : blockS 1000 1001 = true := by decide +kernel
theorem r1001 : blockS 1001 1002 = true := by decide +kernel
theorem r1002 : blockS 1002 1003 = true := by decide +kernel
theorem r1003 : blockS 1003 1004 = true := by decide +kernel
theorem r1004 : blockS 1004 1005 = true := by decide +kernel
theorem r1005 : blockS 1005 1006 = true := by decide +kernel
theorem r1006 : blockS 1006 1007 = true := by decide +kernel
theorem r1007 : blockS 1007 1008 = true := by decide +kernel
theorem r1008 : blockS 1008 1009 = true := by decide +kernel
theorem r1009 : blockS 1009 1010 = true := by decide +kernel
theorem r1010 : blockS 1010 1011 = true := by decide +kernel
theorem r1011 : blockS 1011 1012 = true := by decide +kernel

theorem seg28 : allQ (fun q => blockS q (q + 1)) 987 25 = true := by
  simp only [allQ, Nat.reduceAdd, r987, r988, r989, r990, r991, r992, r993, r994, r995, r996, r997, r998, r999, r1000, r1001, r1002, r1003, r1004, r1005, r1006, r1007, r1008, r1009, r1010, r1011, Bool.and_true]

end FM06.Chunk0.Tail

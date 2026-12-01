import Chunk0.TailCheck

namespace FM06.Chunk0.Tail
open LLS.Check FM06.Chunk0

theorem r1012 : blockS 1012 1013 = true := by decide +kernel
theorem r1013 : blockS 1013 1014 = true := by decide +kernel
theorem r1014 : blockS 1014 1015 = true := by decide +kernel
theorem r1015 : blockS 1015 1016 = true := by decide +kernel
theorem r1016 : blockS 1016 1017 = true := by decide +kernel
theorem r1017 : blockS 1017 1018 = true := by decide +kernel
theorem r1018 : blockS 1018 1019 = true := by decide +kernel
theorem r1019 : blockS 1019 1020 = true := by decide +kernel
theorem r1020 : blockS 1020 1021 = true := by decide +kernel
theorem r1021 : blockS 1021 1022 = true := by decide +kernel
theorem r1022 : blockS 1022 1023 = true := by decide +kernel
theorem r1023 : blockS 1023 1024 = true := by decide +kernel

theorem seg29 : allQ (fun q => blockS q (q + 1)) 1012 12 = true := by
  simp only [allQ, Nat.reduceAdd, r1012, r1013, r1014, r1015, r1016, r1017, r1018, r1019, r1020, r1021, r1022, r1023, Bool.and_true]

end FM06.Chunk0.Tail

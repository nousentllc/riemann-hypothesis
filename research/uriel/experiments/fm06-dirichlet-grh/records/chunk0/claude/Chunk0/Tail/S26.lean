import Chunk0.TailCheck

namespace FM06.Chunk0.Tail
open LLS.Check FM06.Chunk0

theorem r937 : blockS 937 938 = true := by decide +kernel
theorem r938 : blockS 938 939 = true := by decide +kernel
theorem r939 : blockS 939 940 = true := by decide +kernel
theorem r940 : blockS 940 941 = true := by decide +kernel
theorem r941 : blockS 941 942 = true := by decide +kernel
theorem r942 : blockS 942 943 = true := by decide +kernel
theorem r943 : blockS 943 944 = true := by decide +kernel
theorem r944 : blockS 944 945 = true := by decide +kernel
theorem r945 : blockS 945 946 = true := by decide +kernel
theorem r946 : blockS 946 947 = true := by decide +kernel
theorem r947 : blockS 947 948 = true := by decide +kernel
theorem r948 : blockS 948 949 = true := by decide +kernel
theorem r949 : blockS 949 950 = true := by decide +kernel
theorem r950 : blockS 950 951 = true := by decide +kernel
theorem r951 : blockS 951 952 = true := by decide +kernel
theorem r952 : blockS 952 953 = true := by decide +kernel
theorem r953 : blockS 953 954 = true := by decide +kernel
theorem r954 : blockS 954 955 = true := by decide +kernel
theorem r955 : blockS 955 956 = true := by decide +kernel
theorem r956 : blockS 956 957 = true := by decide +kernel
theorem r957 : blockS 957 958 = true := by decide +kernel
theorem r958 : blockS 958 959 = true := by decide +kernel
theorem r959 : blockS 959 960 = true := by decide +kernel
theorem r960 : blockS 960 961 = true := by decide +kernel
theorem r961 : blockS 961 962 = true := by decide +kernel

theorem seg26 : allQ (fun q => blockS q (q + 1)) 937 25 = true := by
  simp only [allQ, Nat.reduceAdd, r937, r938, r939, r940, r941, r942, r943, r944, r945, r946, r947, r948, r949, r950, r951, r952, r953, r954, r955, r956, r957, r958, r959, r960, r961, Bool.and_true]

end FM06.Chunk0.Tail

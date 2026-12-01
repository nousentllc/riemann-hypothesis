import Chunk0.TailCheck

namespace FM06.Chunk0.Tail
open LLS.Check FM06.Chunk0

theorem r962 : blockS 962 963 = true := by decide +kernel
theorem r963 : blockS 963 964 = true := by decide +kernel
theorem r964 : blockS 964 965 = true := by decide +kernel
theorem r965 : blockS 965 966 = true := by decide +kernel
theorem r966 : blockS 966 967 = true := by decide +kernel
theorem r967 : blockS 967 968 = true := by decide +kernel
theorem r968 : blockS 968 969 = true := by decide +kernel
theorem r969 : blockS 969 970 = true := by decide +kernel
theorem r970 : blockS 970 971 = true := by decide +kernel
theorem r971 : blockS 971 972 = true := by decide +kernel
theorem r972 : blockS 972 973 = true := by decide +kernel
theorem r973 : blockS 973 974 = true := by decide +kernel
theorem r974 : blockS 974 975 = true := by decide +kernel
theorem r975 : blockS 975 976 = true := by decide +kernel
theorem r976 : blockS 976 977 = true := by decide +kernel
theorem r977 : blockS 977 978 = true := by decide +kernel
theorem r978 : blockS 978 979 = true := by decide +kernel
theorem r979 : blockS 979 980 = true := by decide +kernel
theorem r980 : blockS 980 981 = true := by decide +kernel
theorem r981 : blockS 981 982 = true := by decide +kernel
theorem r982 : blockS 982 983 = true := by decide +kernel
theorem r983 : blockS 983 984 = true := by decide +kernel
theorem r984 : blockS 984 985 = true := by decide +kernel
theorem r985 : blockS 985 986 = true := by decide +kernel
theorem r986 : blockS 986 987 = true := by decide +kernel

theorem seg27 : allQ (fun q => blockS q (q + 1)) 962 25 = true := by
  simp only [allQ, Nat.reduceAdd, r962, r963, r964, r965, r966, r967, r968, r969, r970, r971, r972, r973, r974, r975, r976, r977, r978, r979, r980, r981, r982, r983, r984, r985, r986, Bool.and_true]

end FM06.Chunk0.Tail

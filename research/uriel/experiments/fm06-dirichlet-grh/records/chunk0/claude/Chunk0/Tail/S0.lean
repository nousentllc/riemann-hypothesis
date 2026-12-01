import Chunk0.TailCheck

namespace FM06.Chunk0.Tail
open LLS.Check FM06.Chunk0

theorem r287 : blockS 287 288 = true := by decide +kernel
theorem r288 : blockS 288 289 = true := by decide +kernel
theorem r289 : blockS 289 290 = true := by decide +kernel
theorem r290 : blockS 290 291 = true := by decide +kernel
theorem r291 : blockS 291 292 = true := by decide +kernel
theorem r292 : blockS 292 293 = true := by decide +kernel
theorem r293 : blockS 293 294 = true := by decide +kernel
theorem r294 : blockS 294 295 = true := by decide +kernel
theorem r295 : blockS 295 296 = true := by decide +kernel
theorem r296 : blockS 296 297 = true := by decide +kernel
theorem r297 : blockS 297 298 = true := by decide +kernel
theorem r298 : blockS 298 299 = true := by decide +kernel
theorem r299 : blockS 299 300 = true := by decide +kernel
theorem r300 : blockS 300 301 = true := by decide +kernel
theorem r301 : blockS 301 302 = true := by decide +kernel
theorem r302 : blockS 302 303 = true := by decide +kernel
theorem r303 : blockS 303 304 = true := by decide +kernel
theorem r304 : blockS 304 305 = true := by decide +kernel
theorem r305 : blockS 305 306 = true := by decide +kernel
theorem r306 : blockS 306 307 = true := by decide +kernel
theorem r307 : blockS 307 308 = true := by decide +kernel
theorem r308 : blockS 308 309 = true := by decide +kernel
theorem r309 : blockS 309 310 = true := by decide +kernel
theorem r310 : blockS 310 311 = true := by decide +kernel
theorem r311 : blockS 311 312 = true := by decide +kernel

theorem seg0 : allQ (fun q => blockS q (q + 1)) 287 25 = true := by
  simp only [allQ, Nat.reduceAdd, r287, r288, r289, r290, r291, r292, r293, r294, r295, r296, r297, r298, r299, r300, r301, r302, r303, r304, r305, r306, r307, r308, r309, r310, r311, Bool.and_true]

end FM06.Chunk0.Tail

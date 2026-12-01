import Chunk0.TailCheck

namespace FM06.Chunk0.Tail
open LLS.Check FM06.Chunk0

theorem r337 : blockS 337 338 = true := by decide +kernel
theorem r338 : blockS 338 339 = true := by decide +kernel
theorem r339 : blockS 339 340 = true := by decide +kernel
theorem r340 : blockS 340 341 = true := by decide +kernel
theorem r341 : blockS 341 342 = true := by decide +kernel
theorem r342 : blockS 342 343 = true := by decide +kernel
theorem r343 : blockS 343 344 = true := by decide +kernel
theorem r344 : blockS 344 345 = true := by decide +kernel
theorem r345 : blockS 345 346 = true := by decide +kernel
theorem r346 : blockS 346 347 = true := by decide +kernel
theorem r347 : blockS 347 348 = true := by decide +kernel
theorem r348 : blockS 348 349 = true := by decide +kernel
theorem r349 : blockS 349 350 = true := by decide +kernel
theorem r350 : blockS 350 351 = true := by decide +kernel
theorem r351 : blockS 351 352 = true := by decide +kernel
theorem r352 : blockS 352 353 = true := by decide +kernel
theorem r353 : blockS 353 354 = true := by decide +kernel
theorem r354 : blockS 354 355 = true := by decide +kernel
theorem r355 : blockS 355 356 = true := by decide +kernel
theorem r356 : blockS 356 357 = true := by decide +kernel
theorem r357 : blockS 357 358 = true := by decide +kernel
theorem r358 : blockS 358 359 = true := by decide +kernel
theorem r359 : blockS 359 360 = true := by decide +kernel
theorem r360 : blockS 360 361 = true := by decide +kernel
theorem r361 : blockS 361 362 = true := by decide +kernel

theorem seg2 : allQ (fun q => blockS q (q + 1)) 337 25 = true := by
  simp only [allQ, Nat.reduceAdd, r337, r338, r339, r340, r341, r342, r343, r344, r345, r346, r347, r348, r349, r350, r351, r352, r353, r354, r355, r356, r357, r358, r359, r360, r361, Bool.and_true]

end FM06.Chunk0.Tail

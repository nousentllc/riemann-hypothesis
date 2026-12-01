import Chunk0.TailCheck

namespace FM06.Chunk0.Tail
open LLS.Check FM06.Chunk0

theorem r387 : blockS 387 388 = true := by decide +kernel
theorem r388 : blockS 388 389 = true := by decide +kernel
theorem r389 : blockS 389 390 = true := by decide +kernel
theorem r390 : blockS 390 391 = true := by decide +kernel
theorem r391 : blockS 391 392 = true := by decide +kernel
theorem r392 : blockS 392 393 = true := by decide +kernel
theorem r393 : blockS 393 394 = true := by decide +kernel
theorem r394 : blockS 394 395 = true := by decide +kernel
theorem r395 : blockS 395 396 = true := by decide +kernel
theorem r396 : blockS 396 397 = true := by decide +kernel
theorem r397 : blockS 397 398 = true := by decide +kernel
theorem r398 : blockS 398 399 = true := by decide +kernel
theorem r399 : blockS 399 400 = true := by decide +kernel
theorem r400 : blockS 400 401 = true := by decide +kernel
theorem r401 : blockS 401 402 = true := by decide +kernel
theorem r402 : blockS 402 403 = true := by decide +kernel
theorem r403 : blockS 403 404 = true := by decide +kernel
theorem r404 : blockS 404 405 = true := by decide +kernel
theorem r405 : blockS 405 406 = true := by decide +kernel
theorem r406 : blockS 406 407 = true := by decide +kernel
theorem r407 : blockS 407 408 = true := by decide +kernel
theorem r408 : blockS 408 409 = true := by decide +kernel
theorem r409 : blockS 409 410 = true := by decide +kernel
theorem r410 : blockS 410 411 = true := by decide +kernel
theorem r411 : blockS 411 412 = true := by decide +kernel

theorem seg4 : allQ (fun q => blockS q (q + 1)) 387 25 = true := by
  simp only [allQ, Nat.reduceAdd, r387, r388, r389, r390, r391, r392, r393, r394, r395, r396, r397, r398, r399, r400, r401, r402, r403, r404, r405, r406, r407, r408, r409, r410, r411, Bool.and_true]

end FM06.Chunk0.Tail

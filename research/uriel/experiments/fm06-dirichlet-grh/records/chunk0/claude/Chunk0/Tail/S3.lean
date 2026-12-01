import Chunk0.TailCheck

namespace FM06.Chunk0.Tail
open LLS.Check FM06.Chunk0

theorem r362 : blockS 362 363 = true := by decide +kernel
theorem r363 : blockS 363 364 = true := by decide +kernel
theorem r364 : blockS 364 365 = true := by decide +kernel
theorem r365 : blockS 365 366 = true := by decide +kernel
theorem r366 : blockS 366 367 = true := by decide +kernel
theorem r367 : blockS 367 368 = true := by decide +kernel
theorem r368 : blockS 368 369 = true := by decide +kernel
theorem r369 : blockS 369 370 = true := by decide +kernel
theorem r370 : blockS 370 371 = true := by decide +kernel
theorem r371 : blockS 371 372 = true := by decide +kernel
theorem r372 : blockS 372 373 = true := by decide +kernel
theorem r373 : blockS 373 374 = true := by decide +kernel
theorem r374 : blockS 374 375 = true := by decide +kernel
theorem r375 : blockS 375 376 = true := by decide +kernel
theorem r376 : blockS 376 377 = true := by decide +kernel
theorem r377 : blockS 377 378 = true := by decide +kernel
theorem r378 : blockS 378 379 = true := by decide +kernel
theorem r379 : blockS 379 380 = true := by decide +kernel
theorem r380 : blockS 380 381 = true := by decide +kernel
theorem r381 : blockS 381 382 = true := by decide +kernel
theorem r382 : blockS 382 383 = true := by decide +kernel
theorem r383 : blockS 383 384 = true := by decide +kernel
theorem r384 : blockS 384 385 = true := by decide +kernel
theorem r385 : blockS 385 386 = true := by decide +kernel
theorem r386 : blockS 386 387 = true := by decide +kernel

theorem seg3 : allQ (fun q => blockS q (q + 1)) 362 25 = true := by
  simp only [allQ, Nat.reduceAdd, r362, r363, r364, r365, r366, r367, r368, r369, r370, r371, r372, r373, r374, r375, r376, r377, r378, r379, r380, r381, r382, r383, r384, r385, r386, Bool.and_true]

end FM06.Chunk0.Tail

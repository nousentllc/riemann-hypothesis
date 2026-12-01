import Chunk0.TailCheck

namespace FM06.Chunk0.Tail
open LLS.Check FM06.Chunk0

theorem r412 : blockS 412 413 = true := by decide +kernel
theorem r413 : blockS 413 414 = true := by decide +kernel
theorem r414 : blockS 414 415 = true := by decide +kernel
theorem r415 : blockS 415 416 = true := by decide +kernel
theorem r416 : blockS 416 417 = true := by decide +kernel
theorem r417 : blockS 417 418 = true := by decide +kernel
theorem r418 : blockS 418 419 = true := by decide +kernel
theorem r419 : blockS 419 420 = true := by decide +kernel
theorem r420 : blockS 420 421 = true := by decide +kernel
theorem r421 : blockS 421 422 = true := by decide +kernel
theorem r422 : blockS 422 423 = true := by decide +kernel
theorem r423 : blockS 423 424 = true := by decide +kernel
theorem r424 : blockS 424 425 = true := by decide +kernel
theorem r425 : blockS 425 426 = true := by decide +kernel
theorem r426 : blockS 426 427 = true := by decide +kernel
theorem r427 : blockS 427 428 = true := by decide +kernel
theorem r428 : blockS 428 429 = true := by decide +kernel
theorem r429 : blockS 429 430 = true := by decide +kernel
theorem r430 : blockS 430 431 = true := by decide +kernel
theorem r431 : blockS 431 432 = true := by decide +kernel
theorem r432 : blockS 432 433 = true := by decide +kernel
theorem r433 : blockS 433 434 = true := by decide +kernel
theorem r434 : blockS 434 435 = true := by decide +kernel
theorem r435 : blockS 435 436 = true := by decide +kernel
theorem r436 : blockS 436 437 = true := by decide +kernel

theorem seg5 : allQ (fun q => blockS q (q + 1)) 412 25 = true := by
  simp only [allQ, Nat.reduceAdd, r412, r413, r414, r415, r416, r417, r418, r419, r420, r421, r422, r423, r424, r425, r426, r427, r428, r429, r430, r431, r432, r433, r434, r435, r436, Bool.and_true]

end FM06.Chunk0.Tail

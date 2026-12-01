import Chunk0.TailCheck

namespace FM06.Chunk0.Tail
open LLS.Check FM06.Chunk0

theorem r312 : blockS 312 313 = true := by decide +kernel
theorem r313 : blockS 313 314 = true := by decide +kernel
theorem r314 : blockS 314 315 = true := by decide +kernel
theorem r315 : blockS 315 316 = true := by decide +kernel
theorem r316 : blockS 316 317 = true := by decide +kernel
theorem r317 : blockS 317 318 = true := by decide +kernel
theorem r318 : blockS 318 319 = true := by decide +kernel
theorem r319 : blockS 319 320 = true := by decide +kernel
theorem r320 : blockS 320 321 = true := by decide +kernel
theorem r321 : blockS 321 322 = true := by decide +kernel
theorem r322 : blockS 322 323 = true := by decide +kernel
theorem r323 : blockS 323 324 = true := by decide +kernel
theorem r324 : blockS 324 325 = true := by decide +kernel
theorem r325 : blockS 325 326 = true := by decide +kernel
theorem r326 : blockS 326 327 = true := by decide +kernel
theorem r327 : blockS 327 328 = true := by decide +kernel
theorem r328 : blockS 328 329 = true := by decide +kernel
theorem r329 : blockS 329 330 = true := by decide +kernel
theorem r330 : blockS 330 331 = true := by decide +kernel
theorem r331 : blockS 331 332 = true := by decide +kernel
theorem r332 : blockS 332 333 = true := by decide +kernel
theorem r333 : blockS 333 334 = true := by decide +kernel
theorem r334 : blockS 334 335 = true := by decide +kernel
theorem r335 : blockS 335 336 = true := by decide +kernel
theorem r336 : blockS 336 337 = true := by decide +kernel

theorem seg1 : allQ (fun q => blockS q (q + 1)) 312 25 = true := by
  simp only [allQ, Nat.reduceAdd, r312, r313, r314, r315, r316, r317, r318, r319, r320, r321, r322, r323, r324, r325, r326, r327, r328, r329, r330, r331, r332, r333, r334, r335, r336, Bool.and_true]

end FM06.Chunk0.Tail

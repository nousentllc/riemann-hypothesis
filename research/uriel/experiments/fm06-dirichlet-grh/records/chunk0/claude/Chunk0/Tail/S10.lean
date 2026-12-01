import Chunk0.TailCheck

namespace FM06.Chunk0.Tail
open LLS.Check FM06.Chunk0

theorem r537 : blockS 537 538 = true := by decide +kernel
theorem r538 : blockS 538 539 = true := by decide +kernel
theorem r539 : blockS 539 540 = true := by decide +kernel
theorem r540 : blockS 540 541 = true := by decide +kernel
theorem r541 : blockS 541 542 = true := by decide +kernel
theorem r542 : blockS 542 543 = true := by decide +kernel
theorem r543 : blockS 543 544 = true := by decide +kernel
theorem r544 : blockS 544 545 = true := by decide +kernel
theorem r545 : blockS 545 546 = true := by decide +kernel
theorem r546 : blockS 546 547 = true := by decide +kernel
theorem r547 : blockS 547 548 = true := by decide +kernel
theorem r548 : blockS 548 549 = true := by decide +kernel
theorem r549 : blockS 549 550 = true := by decide +kernel
theorem r550 : blockS 550 551 = true := by decide +kernel
theorem r551 : blockS 551 552 = true := by decide +kernel
theorem r552 : blockS 552 553 = true := by decide +kernel
theorem r553 : blockS 553 554 = true := by decide +kernel
theorem r554 : blockS 554 555 = true := by decide +kernel
theorem r555 : blockS 555 556 = true := by decide +kernel
theorem r556 : blockS 556 557 = true := by decide +kernel
theorem r557 : blockS 557 558 = true := by decide +kernel
theorem r558 : blockS 558 559 = true := by decide +kernel
theorem r559 : blockS 559 560 = true := by decide +kernel
theorem r560 : blockS 560 561 = true := by decide +kernel
theorem r561 : blockS 561 562 = true := by decide +kernel

theorem seg10 : allQ (fun q => blockS q (q + 1)) 537 25 = true := by
  simp only [allQ, Nat.reduceAdd, r537, r538, r539, r540, r541, r542, r543, r544, r545, r546, r547, r548, r549, r550, r551, r552, r553, r554, r555, r556, r557, r558, r559, r560, r561, Bool.and_true]

end FM06.Chunk0.Tail

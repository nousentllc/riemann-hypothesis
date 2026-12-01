import Chunk0.TailCheck

namespace FM06.Chunk0.Tail
open LLS.Check FM06.Chunk0

theorem r612 : blockS 612 613 = true := by decide +kernel
theorem r613 : blockS 613 614 = true := by decide +kernel
theorem r614 : blockS 614 615 = true := by decide +kernel
theorem r615 : blockS 615 616 = true := by decide +kernel
theorem r616 : blockS 616 617 = true := by decide +kernel
theorem r617 : blockS 617 618 = true := by decide +kernel
theorem r618 : blockS 618 619 = true := by decide +kernel
theorem r619 : blockS 619 620 = true := by decide +kernel
theorem r620 : blockS 620 621 = true := by decide +kernel
theorem r621 : blockS 621 622 = true := by decide +kernel
theorem r622 : blockS 622 623 = true := by decide +kernel
theorem r623 : blockS 623 624 = true := by decide +kernel
theorem r624 : blockS 624 625 = true := by decide +kernel
theorem r625 : blockS 625 626 = true := by decide +kernel
theorem r626 : blockS 626 627 = true := by decide +kernel
theorem r627 : blockS 627 628 = true := by decide +kernel
theorem r628 : blockS 628 629 = true := by decide +kernel
theorem r629 : blockS 629 630 = true := by decide +kernel
theorem r630 : blockS 630 631 = true := by decide +kernel
theorem r631 : blockS 631 632 = true := by decide +kernel
theorem r632 : blockS 632 633 = true := by decide +kernel
theorem r633 : blockS 633 634 = true := by decide +kernel
theorem r634 : blockS 634 635 = true := by decide +kernel
theorem r635 : blockS 635 636 = true := by decide +kernel
theorem r636 : blockS 636 637 = true := by decide +kernel

theorem seg13 : allQ (fun q => blockS q (q + 1)) 612 25 = true := by
  simp only [allQ, Nat.reduceAdd, r612, r613, r614, r615, r616, r617, r618, r619, r620, r621, r622, r623, r624, r625, r626, r627, r628, r629, r630, r631, r632, r633, r634, r635, r636, Bool.and_true]

end FM06.Chunk0.Tail

import Chunk0.TailCheck

namespace FM06.Chunk0.Tail
open LLS.Check FM06.Chunk0

theorem r687 : blockS 687 688 = true := by decide +kernel
theorem r688 : blockS 688 689 = true := by decide +kernel
theorem r689 : blockS 689 690 = true := by decide +kernel
theorem r690 : blockS 690 691 = true := by decide +kernel
theorem r691 : blockS 691 692 = true := by decide +kernel
theorem r692 : blockS 692 693 = true := by decide +kernel
theorem r693 : blockS 693 694 = true := by decide +kernel
theorem r694 : blockS 694 695 = true := by decide +kernel
theorem r695 : blockS 695 696 = true := by decide +kernel
theorem r696 : blockS 696 697 = true := by decide +kernel
theorem r697 : blockS 697 698 = true := by decide +kernel
theorem r698 : blockS 698 699 = true := by decide +kernel
theorem r699 : blockS 699 700 = true := by decide +kernel
theorem r700 : blockS 700 701 = true := by decide +kernel
theorem r701 : blockS 701 702 = true := by decide +kernel
theorem r702 : blockS 702 703 = true := by decide +kernel
theorem r703 : blockS 703 704 = true := by decide +kernel
theorem r704 : blockS 704 705 = true := by decide +kernel
theorem r705 : blockS 705 706 = true := by decide +kernel
theorem r706 : blockS 706 707 = true := by decide +kernel
theorem r707 : blockS 707 708 = true := by decide +kernel
theorem r708 : blockS 708 709 = true := by decide +kernel
theorem r709 : blockS 709 710 = true := by decide +kernel
theorem r710 : blockS 710 711 = true := by decide +kernel
theorem r711 : blockS 711 712 = true := by decide +kernel

theorem seg16 : allQ (fun q => blockS q (q + 1)) 687 25 = true := by
  simp only [allQ, Nat.reduceAdd, r687, r688, r689, r690, r691, r692, r693, r694, r695, r696, r697, r698, r699, r700, r701, r702, r703, r704, r705, r706, r707, r708, r709, r710, r711, Bool.and_true]

end FM06.Chunk0.Tail

import Chunk0.TailCheck

namespace FM06.Chunk0.Tail
open LLS.Check FM06.Chunk0

theorem r712 : blockS 712 713 = true := by decide +kernel
theorem r713 : blockS 713 714 = true := by decide +kernel
theorem r714 : blockS 714 715 = true := by decide +kernel
theorem r715 : blockS 715 716 = true := by decide +kernel
theorem r716 : blockS 716 717 = true := by decide +kernel
theorem r717 : blockS 717 718 = true := by decide +kernel
theorem r718 : blockS 718 719 = true := by decide +kernel
theorem r719 : blockS 719 720 = true := by decide +kernel
theorem r720 : blockS 720 721 = true := by decide +kernel
theorem r721 : blockS 721 722 = true := by decide +kernel
theorem r722 : blockS 722 723 = true := by decide +kernel
theorem r723 : blockS 723 724 = true := by decide +kernel
theorem r724 : blockS 724 725 = true := by decide +kernel
theorem r725 : blockS 725 726 = true := by decide +kernel
theorem r726 : blockS 726 727 = true := by decide +kernel
theorem r727 : blockS 727 728 = true := by decide +kernel
theorem r728 : blockS 728 729 = true := by decide +kernel
theorem r729 : blockS 729 730 = true := by decide +kernel
theorem r730 : blockS 730 731 = true := by decide +kernel
theorem r731 : blockS 731 732 = true := by decide +kernel
theorem r732 : blockS 732 733 = true := by decide +kernel
theorem r733 : blockS 733 734 = true := by decide +kernel
theorem r734 : blockS 734 735 = true := by decide +kernel
theorem r735 : blockS 735 736 = true := by decide +kernel
theorem r736 : blockS 736 737 = true := by decide +kernel

theorem seg17 : allQ (fun q => blockS q (q + 1)) 712 25 = true := by
  simp only [allQ, Nat.reduceAdd, r712, r713, r714, r715, r716, r717, r718, r719, r720, r721, r722, r723, r724, r725, r726, r727, r728, r729, r730, r731, r732, r733, r734, r735, r736, Bool.and_true]

end FM06.Chunk0.Tail

import Chunk0.Tail.S0
import Chunk0.Tail.S1
import Chunk0.Tail.S2
import Chunk0.Tail.S3
import Chunk0.Tail.S4
import Chunk0.Tail.S5
import Chunk0.Tail.S6
import Chunk0.Tail.S7
import Chunk0.Tail.S8
import Chunk0.Tail.S9
import Chunk0.Tail.S10
import Chunk0.Tail.S11
import Chunk0.Tail.S12
import Chunk0.Tail.S13
import Chunk0.Tail.S14
import Chunk0.Tail.S15
import Chunk0.Tail.S16
import Chunk0.Tail.S17
import Chunk0.Tail.S18
import Chunk0.Tail.S19
import Chunk0.Tail.S20
import Chunk0.Tail.S21
import Chunk0.Tail.S22
import Chunk0.Tail.S23
import Chunk0.Tail.S24
import Chunk0.Tail.S25
import Chunk0.Tail.S26
import Chunk0.Tail.S27
import Chunk0.Tail.S28
import Chunk0.Tail.S29

namespace FM06.Chunk0.Tail
open LLS.Check FM06.Chunk0

theorem tail_all : allQ (fun q => blockS q (q + 1)) 287 737 = true := by
  rw [show (737 : Nat) = 25 + 712 from rfl, allQ_add]
  refine Bool.and_eq_true_iff.mpr ⟨seg0, ?_⟩
  show allQ (fun q => blockS q (q + 1)) 312 712 = true
  rw [show (712 : Nat) = 25 + 687 from rfl, allQ_add]
  refine Bool.and_eq_true_iff.mpr ⟨seg1, ?_⟩
  show allQ (fun q => blockS q (q + 1)) 337 687 = true
  rw [show (687 : Nat) = 25 + 662 from rfl, allQ_add]
  refine Bool.and_eq_true_iff.mpr ⟨seg2, ?_⟩
  show allQ (fun q => blockS q (q + 1)) 362 662 = true
  rw [show (662 : Nat) = 25 + 637 from rfl, allQ_add]
  refine Bool.and_eq_true_iff.mpr ⟨seg3, ?_⟩
  show allQ (fun q => blockS q (q + 1)) 387 637 = true
  rw [show (637 : Nat) = 25 + 612 from rfl, allQ_add]
  refine Bool.and_eq_true_iff.mpr ⟨seg4, ?_⟩
  show allQ (fun q => blockS q (q + 1)) 412 612 = true
  rw [show (612 : Nat) = 25 + 587 from rfl, allQ_add]
  refine Bool.and_eq_true_iff.mpr ⟨seg5, ?_⟩
  show allQ (fun q => blockS q (q + 1)) 437 587 = true
  rw [show (587 : Nat) = 25 + 562 from rfl, allQ_add]
  refine Bool.and_eq_true_iff.mpr ⟨seg6, ?_⟩
  show allQ (fun q => blockS q (q + 1)) 462 562 = true
  rw [show (562 : Nat) = 25 + 537 from rfl, allQ_add]
  refine Bool.and_eq_true_iff.mpr ⟨seg7, ?_⟩
  show allQ (fun q => blockS q (q + 1)) 487 537 = true
  rw [show (537 : Nat) = 25 + 512 from rfl, allQ_add]
  refine Bool.and_eq_true_iff.mpr ⟨seg8, ?_⟩
  show allQ (fun q => blockS q (q + 1)) 512 512 = true
  rw [show (512 : Nat) = 25 + 487 from rfl, allQ_add]
  refine Bool.and_eq_true_iff.mpr ⟨seg9, ?_⟩
  show allQ (fun q => blockS q (q + 1)) 537 487 = true
  rw [show (487 : Nat) = 25 + 462 from rfl, allQ_add]
  refine Bool.and_eq_true_iff.mpr ⟨seg10, ?_⟩
  show allQ (fun q => blockS q (q + 1)) 562 462 = true
  rw [show (462 : Nat) = 25 + 437 from rfl, allQ_add]
  refine Bool.and_eq_true_iff.mpr ⟨seg11, ?_⟩
  show allQ (fun q => blockS q (q + 1)) 587 437 = true
  rw [show (437 : Nat) = 25 + 412 from rfl, allQ_add]
  refine Bool.and_eq_true_iff.mpr ⟨seg12, ?_⟩
  show allQ (fun q => blockS q (q + 1)) 612 412 = true
  rw [show (412 : Nat) = 25 + 387 from rfl, allQ_add]
  refine Bool.and_eq_true_iff.mpr ⟨seg13, ?_⟩
  show allQ (fun q => blockS q (q + 1)) 637 387 = true
  rw [show (387 : Nat) = 25 + 362 from rfl, allQ_add]
  refine Bool.and_eq_true_iff.mpr ⟨seg14, ?_⟩
  show allQ (fun q => blockS q (q + 1)) 662 362 = true
  rw [show (362 : Nat) = 25 + 337 from rfl, allQ_add]
  refine Bool.and_eq_true_iff.mpr ⟨seg15, ?_⟩
  show allQ (fun q => blockS q (q + 1)) 687 337 = true
  rw [show (337 : Nat) = 25 + 312 from rfl, allQ_add]
  refine Bool.and_eq_true_iff.mpr ⟨seg16, ?_⟩
  show allQ (fun q => blockS q (q + 1)) 712 312 = true
  rw [show (312 : Nat) = 25 + 287 from rfl, allQ_add]
  refine Bool.and_eq_true_iff.mpr ⟨seg17, ?_⟩
  show allQ (fun q => blockS q (q + 1)) 737 287 = true
  rw [show (287 : Nat) = 25 + 262 from rfl, allQ_add]
  refine Bool.and_eq_true_iff.mpr ⟨seg18, ?_⟩
  show allQ (fun q => blockS q (q + 1)) 762 262 = true
  rw [show (262 : Nat) = 25 + 237 from rfl, allQ_add]
  refine Bool.and_eq_true_iff.mpr ⟨seg19, ?_⟩
  show allQ (fun q => blockS q (q + 1)) 787 237 = true
  rw [show (237 : Nat) = 25 + 212 from rfl, allQ_add]
  refine Bool.and_eq_true_iff.mpr ⟨seg20, ?_⟩
  show allQ (fun q => blockS q (q + 1)) 812 212 = true
  rw [show (212 : Nat) = 25 + 187 from rfl, allQ_add]
  refine Bool.and_eq_true_iff.mpr ⟨seg21, ?_⟩
  show allQ (fun q => blockS q (q + 1)) 837 187 = true
  rw [show (187 : Nat) = 25 + 162 from rfl, allQ_add]
  refine Bool.and_eq_true_iff.mpr ⟨seg22, ?_⟩
  show allQ (fun q => blockS q (q + 1)) 862 162 = true
  rw [show (162 : Nat) = 25 + 137 from rfl, allQ_add]
  refine Bool.and_eq_true_iff.mpr ⟨seg23, ?_⟩
  show allQ (fun q => blockS q (q + 1)) 887 137 = true
  rw [show (137 : Nat) = 25 + 112 from rfl, allQ_add]
  refine Bool.and_eq_true_iff.mpr ⟨seg24, ?_⟩
  show allQ (fun q => blockS q (q + 1)) 912 112 = true
  rw [show (112 : Nat) = 25 + 87 from rfl, allQ_add]
  refine Bool.and_eq_true_iff.mpr ⟨seg25, ?_⟩
  show allQ (fun q => blockS q (q + 1)) 937 87 = true
  rw [show (87 : Nat) = 25 + 62 from rfl, allQ_add]
  refine Bool.and_eq_true_iff.mpr ⟨seg26, ?_⟩
  show allQ (fun q => blockS q (q + 1)) 962 62 = true
  rw [show (62 : Nat) = 25 + 37 from rfl, allQ_add]
  refine Bool.and_eq_true_iff.mpr ⟨seg27, ?_⟩
  show allQ (fun q => blockS q (q + 1)) 987 37 = true
  rw [show (37 : Nat) = 25 + 12 from rfl, allQ_add]
  refine Bool.and_eq_true_iff.mpr ⟨seg28, ?_⟩
  show allQ (fun q => blockS q (q + 1)) 1012 12 = true
  exact seg29

end FM06.Chunk0.Tail

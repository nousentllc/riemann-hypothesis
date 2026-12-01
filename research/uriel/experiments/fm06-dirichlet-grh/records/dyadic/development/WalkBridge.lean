import Schedule
import Arithmetic
namespace FM06.Dyadic

private theorem sameLo : l53 = Arithmetic.l53 := rfl
private theorem sameHi : h53 = Arithmetic.h53 := rfl
private theorem sameEntries : entries = Arithmetic.entries := rfl
private theorem sameStatic (d : LLS.Check.BD) : staticTab d = Arithmetic.staticTab d := by
  unfold staticTab Arithmetic.staticTab
  rw [sameLo, sameEntries]
private theorem sameMargin (d : LLS.Check.BD) : marginTab d = Arithmetic.marginTab d := by
  unfold marginTab Arithmetic.marginTab
  simp only [sameLo, sameHi, sameEntries]
private theorem sameValid (a : Nat) (r : Row) : valid a r = Arithmetic.valid a r := by
  unfold valid Arithmetic.valid
  simp only [sameStatic, sameMargin]
theorem walk_bridge (a : Nat) (xs : List Row) : walk a xs = Arithmetic.walk a xs := by
  induction xs generalizing a with
  | nil => rfl
  | cons r rs ih =>
    exact congrArg₂ Bool.and (sameValid a r) (ih (a+1))
end FM06.Dyadic

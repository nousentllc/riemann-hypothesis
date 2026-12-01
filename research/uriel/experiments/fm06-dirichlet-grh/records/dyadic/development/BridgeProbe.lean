import Schedule
import Arithmetic
namespace FM06.Dyadic
example (a : Nat) (xs : List Row) : walk a xs = Arithmetic.walk a xs := by
  induction xs generalizing a with
  | nil => rfl
  | cons r rs ih =>
    exact congrArg₂ Bool.and (show valid a r = Arithmetic.valid a r from rfl) (ih (a+1))
end FM06.Dyadic

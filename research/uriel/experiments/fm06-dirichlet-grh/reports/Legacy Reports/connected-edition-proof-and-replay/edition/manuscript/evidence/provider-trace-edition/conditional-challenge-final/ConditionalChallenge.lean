import BoundStatements
import Mathlib.NumberTheory.LSeries.DirichletContinuation
namespace Erdos985
def DirichletLNonvanishingRightOfHalf : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    1 / 2 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0
end Erdos985
namespace FM06.FinalFinite
theorem bach (hGRH : Erdos985.DirichletLNonvanishingRightOfHalf) : Ankeny.BachSubgroupBound 2 := by sorry
theorem miller (hGRH : Erdos985.DirichletLNonvanishingRightOfHalf) : Miller.MillerStatement 2 := by sorry
end FM06.FinalFinite

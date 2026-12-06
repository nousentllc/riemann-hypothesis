import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Independent specification. The namespaces allow direct comparison to the archived theorem names.
The only imports are Mathlib modules. The subgroup carrier consists of units and the second
statement uses a positive natural base with no explicit unit or upper-residue restriction. -/
namespace Ankeny

def BachSubgroupBound (c : ℝ) : Prop :=
  ∀ (q : ℕ) [NeZero q], ∀ H : Subgroup (ZMod q)ˣ, H ≠ ⊤ →
    ∃ a : (ZMod q)ˣ, a ∉ H ∧ ((a : ZMod q).val : ℝ) ≤ c * Real.log q ^ 2

end Ankeny

axiom FM06.LogGap.unlimitedMiller : ℕ → Bool
theorem FM06.Primality.referenceOfExactBachType (h : Ankeny.BachSubgroupBound 1) (n : ℕ) :
    FM06.LogGap.unlimitedMiller n = true ↔ n.Prime := by sorry

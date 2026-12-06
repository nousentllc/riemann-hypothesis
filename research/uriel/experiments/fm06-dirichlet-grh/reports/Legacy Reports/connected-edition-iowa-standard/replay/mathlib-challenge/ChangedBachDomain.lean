import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Independent specification. The namespaces allow direct comparison to the archived theorem names.
The only imports are Mathlib modules. The subgroup carrier consists of units and the second
statement uses a positive natural base with no explicit unit or upper-residue restriction. -/
namespace Ankeny

def BachSubgroupBound (c : ℝ) : Prop :=
  ∀ (q : ℕ) [NeZero q], ∀ H : Subgroup (ZMod q)ˣ, H ≠ ⊤ →
    ∃ a : ZMod q, 0 < a.val ∧ (∀ u : (ZMod q)ˣ, u ∈ H → (u : ZMod q) ≠ a) ∧ (a.val : ℝ) ≤ c * Real.log q ^ 2

end Ankeny

namespace Miller

def IsStrongProbablePrime (n a : ℕ) : Prop :=
  let s := (n - 1).factorization 2
  let d := (n - 1) / 2 ^ s
  (a : ZMod n) ^ d = 1 ∨ ∃ r < s, (a : ZMod n) ^ (2 ^ r * d) = -1

def MillerStatement (c : ℝ) : Prop :=
  ∀ n : ℕ, Odd n → 1 < n → ¬ n.Prime →
    ∃ a : ℕ, 0 < a ∧ (a : ℝ) ≤ c * Real.log n ^ 2 ∧ ¬ IsStrongProbablePrime n a

end Miller
namespace FM06.ProviderReplay
theorem bach : Ankeny.BachSubgroupBound 2 := by sorry
theorem miller : Miller.MillerStatement 2 := by sorry
end FM06.ProviderReplay

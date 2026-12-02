import ProviderPremise

namespace FM06.ProviderPremise.Control

def pastOne : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    1 < s.re → (χ ≠ 1 ∨ s ≠ 1) → DirichletCharacter.LFunction χ s ≠ 0

-- Intentional negative control. The altered threshold must fail reflexivity.
example : pastOne = Erdos985.DirichletLNonvanishingRightOfHalf := rfl

end FM06.ProviderPremise.Control

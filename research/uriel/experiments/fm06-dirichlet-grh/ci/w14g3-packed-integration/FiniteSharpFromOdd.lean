import SmallBands
import FinalBandFromOdd
import W09Elementary

namespace FM06.FiniteSharp
open FM06.Obstruction
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- This is the exact sole finite-domain premise still under verification.
It is deliberately not declared as an axiom. -/
def OddPremise : Prop :=
  ∀ f l (χ : DirichletCharacter ℂ f), f≠0 → f≤10000000 →
    l.Prime → 3≤l → χ.IsPrimitive → orderOf χ=l →
    10000000<obstructionCost f 167 χ

/-- Finite sharp generation cutoff, with the explicit odd 10M premise.
The numeric bound is real-valued, while the witness is an integer cutoff. -/
theorem finiteSharpFromOdd {n : ℕ} [NeZero n] (h3 : 3≤n)
    (hB : n≤10000000) (hodd : OddPremise) :
    ∃ y : ℕ, ¬ generationFails n y ∧ (y:ℝ) ≤ FM06.W09.sharpBound n ∧
      (3<n → (y:ℝ) < FM06.W09.sharpBound n) := by
  by_cases hEq : n=3
  · subst n
    refine ⟨2,FM06.SmallBandIntegration.band1 (by decide) (by decide),?_,?_⟩
    · rw [FM06.W09.sharpAtThree]
      norm_num
    · intro h
      omega
  · have h4 : 4≤n := by omega
    by_cases h2 : n≤5
    · have hy := FM06.W09.band4 (n:=n) (by omega)
      exact ⟨3,FM06.SmallBandIntegration.band2 (by omega) h2,hy.le,fun _=>hy⟩
    ·
      by_cases h3 : n≤11
      · have hy := FM06.W09.band6 (n:=n) (by omega)
        exact ⟨5,FM06.SmallBandIntegration.band3 (by omega) h3,hy.le,fun _=>hy⟩
      ·
        by_cases h4 : n≤19
        · have hy := FM06.W09.band12 (n:=n) (by omega)
          exact ⟨7,FM06.SmallBandIntegration.band4 (by omega) h4,hy.le,fun _=>hy⟩
        ·
          by_cases h5 : n≤69
          · have hy := FM06.W09.band20 (n:=n) (by omega)
            exact ⟨13,FM06.SmallBandIntegration.band5 (by omega) h5,hy.le,fun _=>hy⟩
          ·
            by_cases h6 : n≤713
            · have hy := FM06.W09.band70 (n:=n) (by omega)
              exact ⟨29,FM06.SmallBandIntegration.band6 (by omega) h6,hy.le,fun _=>hy⟩
            ·
              by_cases h7 : n≤22901
              · have hy := FM06.W09.band714 (n:=n) (by omega)
                exact ⟨71,FM06.SmallBandIntegration.band7 (by omega) h7,hy.le,fun _=>hy⟩
              ·
                have hy := FM06.W09.band22902 (n:=n) (by omega)
                exact ⟨167,FM06.FinalBandIntegration.finalBandFromOdd (by omega) hB hodd,hy.le,fun _=>hy⟩

#print axioms OddPremise
#print axioms finiteSharpFromOdd
end FM06.FiniteSharp

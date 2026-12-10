import QuadAll
import QuadraticIntegration
import OddBudget

namespace FM06.FinalBandIntegration
open FM06.Obstruction FM06.QuadraticFast FM06.SignedEnumerator
  FM06.QuadraticExecution FM06.QuadraticIntegration FM06.OddBudget
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- The quadratic branch is a concrete kernel-accepted empty list at cutoff 97.
The remaining explicit premise is exactly the complete odd-conductor theorem
at budget 10^7 and cutoff 167. No analytic premise is introduced here. -/
theorem finalBandFromOdd {n : ℕ} [NeZero n] (hnA : 22902≤n)
    (hnB : n≤10000000)
    (hodd : ∀ f l (χ : DirichletCharacter ℂ f), f≠0 → f≤10000000 →
      l.Prime → 3≤l → χ.IsPrimitive → orderOf χ=l →
      10000000<obstructionCost f 167 χ) :
    ¬ generationFails n 167 := by
  apply boundedGenerationFromConductorBudgets 10000000 n 167 hnB
  · intro f χ hf hp ho hd
    letI : NeZero f := ⟨hf⟩
    exact primitiveQuadraticCostExcluded χ hp ho
      (Nat.pos_of_ne_zero (NeZero.ne n)) hnA hnB
      (b8_0_7507ps.map SignTable.p) (b8_0_7507ts.map SignTable.p)
      b8_0_7507nodup b8_0_7507primeComplete (by decide)
      (fun q hq => of_decide_eq_true (List.all_eq_true.mp b8_0_7507period q hq))
      finalEmpty (costAtSmallerCutoff χ (by decide : 97≤167) hd)
  · exact hodd
#print axioms finalBandFromOdd
end FM06.FinalBandIntegration

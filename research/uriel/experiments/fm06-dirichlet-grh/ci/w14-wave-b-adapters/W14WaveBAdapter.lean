import FiniteSharpFromOdd
import W09GlobalEnvelope

/-! The finite interface between the accepted packed implication and the
W09 global envelope. The odd-conductor proposition remains an explicit
argument until the complete aggregate is imported in W14WaveBFinite. -/
namespace FM06.WaveB

open FM06.FiniteSharp FM06.W09.Global
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- Install the nonzero instance using the existing lower domain bound.
The output is exactly the finite proposition used by globalSharp. -/
theorem finitePremiseFromOdd (hodd : OddPremise) : FinitePremise := by
  intro n h3 hB
  letI : NeZero n := ⟨by omega⟩
  exact finiteSharpFromOdd h3 hB hodd

/-- The analytic obligations remain visible after supplying the finite
odd-conductor proposition. -/
theorem globalSharpFromOdd (hodd : OddPremise) (hm : MiddlePremises)
    (hLLS : LLSOutside) (hT : TailArithmetic) (n : ℕ) (hn : 3 ≤ n) :
    SharpWitness n := by
  exact globalSharp (finitePremiseFromOdd hodd) hm hLLS hT n hn

#check (finitePremiseFromOdd : OddPremise → FinitePremise)
#print axioms finitePremiseFromOdd
#print axioms globalSharpFromOdd

end FM06.WaveB

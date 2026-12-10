import OddScaleAll10M
import W14WaveBAdapter

/-! The finite bound obtained from the actual complete 100-batch aggregate.
This file must be compiled with the accepted production and G3 modules in
one compatible environment before either declaration is accepted. -/
namespace FM06.WaveB

open FM06.FiniteSharp FM06.W09.Global
set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- Convert the aggregate's nonzero typeclass and argument order to the
explicit finite implication interface without changing its domain. -/
theorem oddPremise : OddPremise := by
  intro f l χ hf0 hfB hl hl3 hp ho
  letI : NeZero f := ⟨hf0⟩
  exact FM06.OddScale.B10000000Y167.completeOdd hfB χ hl hl3 ho hp

/-- All moduli from 3 through 10,000,000, with strictness above 3. -/
theorem finitePremise : FinitePremise :=
  finitePremiseFromOdd oddPremise

/-- The global conclusion with the finite premise discharged. The three
analytic propositions remain explicit arguments. -/
theorem globalSharpFromFinite (hm : MiddlePremises) (hLLS : LLSOutside)
    (hT : TailArithmetic) (n : ℕ) (hn : 3 ≤ n) : SharpWitness n := by
  exact globalSharp finitePremise hm hLLS hT n hn

#check (oddPremise : OddPremise)
#check (finitePremise : FinitePremise)
#print axioms oddPremise
#print axioms finitePremise
#print axioms globalSharpFromFinite

end FM06.WaveB

import W09GlobalEnvelope
import W09UniformTail

/-! Connect the accepted uniform arithmetic comparison to the exact global
tail interface. The external LLS theorem and middle analytic exclusions remain
explicit proposition arguments; this module introduces no analytic axiom. -/
namespace FM06.W09.TailAdapter
open FM06.W09

/-- The uniform-tail result supplies both the global domain guard and its
strict arithmetic comparison. -/
theorem tailArithmetic : Global.TailArithmetic := by
  intro q hL
  refine ⟨UniformTail.tailQGe3000 q hL, ?_⟩
  simpa only [Global.llsBound, Global.llsB, UniformTail.llsB]
    using UniformTail.uniformLLSTail q hL

/-- Tail generation now requires only the precise external LLS input. -/
theorem tailSharp (hLLS : Global.LLSOutside) (q : ℕ)
    (hL : 58 ≤ Real.log (q : ℝ)) : Global.SharpWitness q :=
  Global.tailAssembly hLLS tailArithmetic q hL

/-- The global envelope with the arithmetic tail premise discharged. -/
theorem globalSharp (hf : Global.FinitePremise) (hm : Global.MiddlePremises)
    (hLLS : Global.LLSOutside) (n : ℕ) (hn : 3 ≤ n) :
    Global.SharpWitness n :=
  Global.globalSharp hf hm hLLS tailArithmetic n hn

#check tailArithmetic
#print axioms tailArithmetic
#check tailSharp
#print axioms tailSharp
#check globalSharp
#print axioms globalSharp
end FM06.W09.TailAdapter

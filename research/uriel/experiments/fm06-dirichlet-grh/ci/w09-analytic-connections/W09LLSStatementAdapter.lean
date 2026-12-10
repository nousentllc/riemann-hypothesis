import W09GlobalEnvelope
import LLS.Statement

/-!
Exact representation bridge for the existing W09 LLSOutside interface.

STATUS: source candidate only; this file has not yet been compiled here.
It is a logical adapter, not an analytic proof. Its input is the upstream
LLS Theorem 1.1(1) proposition.
-/

namespace FM06.W09.LLSAdapter

theorem llsOutsideOfTheorem11
    (hLLS : LLS.LeastPrimeOutsideSubgroup) :
    FM06.W09.Global.LLSOutside := by
  intro q hq H hH
  obtain ⟨p, hp, hcop, hout, hbound⟩ := hLLS q hq H hH
  refine ⟨p, ZMod.unitOfCoprime p hcop, hp, ?_, hout, ?_⟩
  · simp only [ZMod.coe_unitOfCoprime]
  · simpa only [FM06.W09.Global.llsBound, FM06.W09.Global.llsB,
      LLS.B, LLS.A] using hbound

end FM06.W09.LLSAdapter

#check FM06.W09.LLSAdapter.llsOutsideOfTheorem11
#print axioms FM06.W09.LLSAdapter.llsOutsideOfTheorem11

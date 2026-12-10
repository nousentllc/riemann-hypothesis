import W09LLSStatementAdapter
import LLS.Thm11.Main

/-!
Apply the pinned analytic theorem without changing the W09 interface.

STATUS: source candidate only; this file has not yet been compiled here.
This replaces LLSOutside with the explicit Dirichlet nonvanishing premise.
It does not discharge that premise and imports no nonvanishing provider.
-/

namespace FM06.W09.LLSAdapter

theorem llsOutsideOfGRH
    (hGRH : Erdos985.DirichletLNonvanishingRightOfHalf) :
    FM06.W09.Global.LLSOutside :=
  llsOutsideOfTheorem11
    (LLS.Thm11.leastPrimeOutsideSubgroup_of_GRH hGRH)

end FM06.W09.LLSAdapter

#check LLS.Thm11.leastPrimeOutsideSubgroup_of_GRH
#print axioms LLS.Thm11.leastPrimeOutsideSubgroup_of_GRH
#check FM06.W09.LLSAdapter.llsOutsideOfGRH
#print axioms FM06.W09.LLSAdapter.llsOutsideOfGRH

import Main
import RemainingConsumers
import UnlimitedCutoff

namespace FM06.ShortProvider

theorem premise : Erdos985.DirichletLNonvanishingRightOfHalf :=
  LFunction_ne_zero_of_half_lt_re

theorem bach : Ankeny.BachSubgroupBound 2 := FM06.FinalFinite.bach premise

theorem miller : Miller.MillerStatement 2 := FM06.FinalFinite.miller premise

theorem decidesPrime (n : ℕ) : FM06.LogGap.unlimitedMiller n = true ↔ n.Prime :=
  FM06.LogGap.unlimitedMiller_iff_prime bach n

end FM06.ShortProvider

#print FM06.ShortProvider.premise
#check FM06.ShortProvider.bach
#check FM06.ShortProvider.miller
#check FM06.ShortProvider.decidesPrime
#print axioms FM06.ShortProvider.premise
#print axioms FM06.ShortProvider.bach
#print axioms FM06.ShortProvider.miller
#print axioms FM06.ShortProvider.decidesPrime

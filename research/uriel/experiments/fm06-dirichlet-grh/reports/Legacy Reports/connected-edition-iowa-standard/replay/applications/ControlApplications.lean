import LLS.Bach2.Main2
import RemainingConsumers

theorem bach2_unconditional (provider : Erdos985.DirichletLNonvanishingRightOfHalf) : Ankeny.BachSubgroupBound 2 :=
  LLS.bach2_of_GRH provider

theorem miller2_unconditional (provider : Erdos985.DirichletLNonvanishingRightOfHalf) : Miller.MillerStatement 2 :=
  LLS.miller2_of_GRH provider

namespace FM06.ProviderReplay

theorem bach (provider : Erdos985.DirichletLNonvanishingRightOfHalf) : Ankeny.BachSubgroupBound 2 :=
  FM06.FinalFinite.bach provider

theorem miller (provider : Erdos985.DirichletLNonvanishingRightOfHalf) : Miller.MillerStatement 2 :=
  FM06.FinalFinite.miller provider

end FM06.ProviderReplay

#check bach2_unconditional
#print axioms bach2_unconditional
#check miller2_unconditional
#print axioms miller2_unconditional
#check FM06.ProviderReplay.bach
#print axioms FM06.ProviderReplay.bach
#check FM06.ProviderReplay.miller
#print axioms FM06.ProviderReplay.miller

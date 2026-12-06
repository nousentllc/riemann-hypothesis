import Main
import LLS.Bach2.Main2
import RemainingConsumers

theorem bach2_unconditional : Ankeny.BachSubgroupBound 2 :=
  LLS.bach2_of_GRH LFunction_ne_zero_of_half_lt_re

theorem miller2_unconditional : Miller.MillerStatement 2 :=
  LLS.miller2_of_GRH LFunction_ne_zero_of_half_lt_re

namespace FM06.ProviderReplay

theorem bach : Ankeny.BachSubgroupBound 2 :=
  FM06.FinalFinite.bach LFunction_ne_zero_of_half_lt_re

theorem miller : Miller.MillerStatement 2 :=
  FM06.FinalFinite.miller LFunction_ne_zero_of_half_lt_re

end FM06.ProviderReplay

#check bach2_unconditional
#print axioms bach2_unconditional
#check miller2_unconditional
#print axioms miller2_unconditional
#check FM06.ProviderReplay.bach
#print axioms FM06.ProviderReplay.bach
#check FM06.ProviderReplay.miller
#print axioms FM06.ProviderReplay.miller

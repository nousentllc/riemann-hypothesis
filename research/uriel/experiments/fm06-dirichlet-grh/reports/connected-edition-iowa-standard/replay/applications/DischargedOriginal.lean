import Main
import LLS.Bach2.Main2

theorem bach2_unconditional : Ankeny.BachSubgroupBound 2 :=
  LLS.bach2_of_GRH LFunction_ne_zero_of_half_lt_re

theorem miller2_unconditional : Miller.MillerStatement 2 :=
  LLS.miller2_of_GRH LFunction_ne_zero_of_half_lt_re

#check bach2_unconditional
#print axioms bach2_unconditional
#check miller2_unconditional
#print axioms miller2_unconditional

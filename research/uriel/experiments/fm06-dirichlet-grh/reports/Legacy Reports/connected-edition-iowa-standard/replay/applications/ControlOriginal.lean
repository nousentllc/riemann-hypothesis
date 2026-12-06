import LLS.Bach2.Main2

theorem bach2_unconditional (provider : Erdos985.DirichletLNonvanishingRightOfHalf) : Ankeny.BachSubgroupBound 2 :=
  LLS.bach2_of_GRH provider

theorem miller2_unconditional (provider : Erdos985.DirichletLNonvanishingRightOfHalf) : Miller.MillerStatement 2 :=
  LLS.miller2_of_GRH provider

#check bach2_unconditional
#print axioms bach2_unconditional
#check miller2_unconditional
#print axioms miller2_unconditional

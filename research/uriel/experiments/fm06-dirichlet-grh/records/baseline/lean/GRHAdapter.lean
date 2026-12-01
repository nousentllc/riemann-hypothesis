import FM06AllNaturals
import LLS.Bach2.Main2

namespace FM06

theorem deterministicMiller_iff_prime_of_GRH
    (h : Erdos985.DirichletLNonvanishingRightOfHalf) (n : ℕ) :
    deterministicMiller n = true ↔ n.Prime :=
  deterministicMiller_iff_prime (LLS.bach2_of_GRH h) n

set_option pp.all true in
#check deterministicMiller_iff_prime_of_GRH
#print axioms deterministicMiller_iff_prime_of_GRH
#print deterministicMiller_iff_prime_of_GRH

end FM06

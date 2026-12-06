import Ankeny.Statement
import UnlimitedCutoff

namespace FM06.TotalInterface

theorem sameBound (c : ℝ) :
    Ankeny.BachSubgroupBound c = Miller.BachSubgroupBound c := rfl

theorem reference_of_ankeny (h : Ankeny.BachSubgroupBound 2) (n : ℕ) :
    FM06.LogGap.unlimitedMiller n = true ↔ n.Prime :=
  FM06.LogGap.unlimitedMiller_iff_prime h n

#check sameBound
#print axioms sameBound
#check reference_of_ankeny
#print axioms reference_of_ankeny

end FM06.TotalInterface

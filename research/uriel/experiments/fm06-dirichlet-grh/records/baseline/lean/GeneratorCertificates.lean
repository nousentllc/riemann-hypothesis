import Ankeny.Checker

namespace FM06

theorem reaches_q3 : Ankeny.Checker.reachesAll 3 [2] = true := by decide +kernel
theorem reaches_q5 : Ankeny.Checker.reachesAll 5 [2] = true := by decide +kernel
theorem reaches_q6 : Ankeny.Checker.reachesAll 6 [5] = true := by decide +kernel

theorem generators_q3 : Subgroup.closure (Ankeny.Checker.smallUnits 3 2) = ⊤ := by
  apply Ankeny.Checker.closure_eq_top_of_reachesAll 3 2 [2] _ reaches_q3
  intro g hg
  simp only [List.mem_singleton] at hg
  subst g
  norm_num

theorem generators_q5 : Subgroup.closure (Ankeny.Checker.smallUnits 5 2) = ⊤ := by
  apply Ankeny.Checker.closure_eq_top_of_reachesAll 5 2 [2] _ reaches_q5
  intro g hg
  simp only [List.mem_singleton] at hg
  subst g
  norm_num

theorem generators_q6 : Subgroup.closure (Ankeny.Checker.smallUnits 6 5) = ⊤ := by
  apply Ankeny.Checker.closure_eq_top_of_reachesAll 6 5 [5] _ reaches_q6
  intro g hg
  simp only [List.mem_singleton] at hg
  subst g
  norm_num

#print axioms generators_q3
#print axioms generators_q5
#print axioms generators_q6
end FM06

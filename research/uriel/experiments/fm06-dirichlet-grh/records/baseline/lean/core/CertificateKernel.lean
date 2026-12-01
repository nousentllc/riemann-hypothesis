import AnkenyCheck
theorem certificate_q3 : Ankeny.Checker.reachesAll 3 [2] = true := by decide +kernel
theorem certificate_q5 : Ankeny.Checker.reachesAll 5 [2] = true := by decide +kernel
theorem certificate_q6 : Ankeny.Checker.reachesAll 6 [5] = true := by decide +kernel
#print axioms certificate_q3
#print axioms certificate_q5
#print axioms certificate_q6
#print certificate_q3
#print certificate_q5
#print certificate_q6

import LLSCheck
set_option maxRecDepth 20000
set_option exponentiation.threshold 20000
theorem powBound : 2^8360 ≤ (287:Nat)^1024 ∧ (287:Nat)^1024 < 2^(8360+1) := by decide +kernel
#print axioms powBound
theorem directLog : ((287:Nat)^1024).log2 = 8360 := by decide +kernel
#print axioms directLog
theorem primePrefix : ((List.range 65).filter LLS.Check.isPrimeB).length = 18 := by decide +kernel
#print axioms primePrefix

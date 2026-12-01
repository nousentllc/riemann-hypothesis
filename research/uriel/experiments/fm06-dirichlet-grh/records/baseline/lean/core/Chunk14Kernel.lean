import LLSCheck
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 4096
theorem chunk14_kernel : LLS.Check.checkChunk 64 0 (2^100) (2^2500) = true := by decide +kernel
#print axioms chunk14_kernel

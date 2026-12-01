import LLSCheck
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem chunk14_native : LLS.Check.checkChunk 64 0 (2^100) (2^2500) = true := by native_decide
#print axioms chunk14_native

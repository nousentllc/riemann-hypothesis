import LLSCheck
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem pilot_kernel : LLS.Check.checkChunk 1024 0 5 7 = true := by decide +kernel
#print axioms pilot_kernel
#print pilot_kernel

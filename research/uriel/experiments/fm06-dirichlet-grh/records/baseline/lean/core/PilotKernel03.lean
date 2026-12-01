import LLSCheck
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem pilot_kernel : LLS.Check.checkChunk 1024 10 3 4 = true := by decide +kernel
#print axioms pilot_kernel
#print pilot_kernel

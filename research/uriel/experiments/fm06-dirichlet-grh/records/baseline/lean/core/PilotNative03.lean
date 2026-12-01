import LLSCheck
theorem pilot_native : LLS.Check.checkChunk 1024 10 3 4 = true := by native_decide
#print axioms pilot_native
#print pilot_native

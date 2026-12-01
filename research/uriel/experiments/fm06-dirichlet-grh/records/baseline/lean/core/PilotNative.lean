import LLSCheck
theorem pilot_native : LLS.Check.checkChunk 1024 0 5 7 = true := by native_decide
#print axioms pilot_native
#print pilot_native

import LLSCheck
open LLS.Check
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
theorem direct287 : blockOK 1024 287 288 = true := by decide_cbv
#print axioms direct287

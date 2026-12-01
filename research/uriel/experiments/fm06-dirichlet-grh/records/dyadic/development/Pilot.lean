import Dyadic
namespace FM06.Dyadic
set_option maxRecDepth 60000
set_option maxHeartbeats 8000000
theorem pilot : checked 100 121 = true := by decide +kernel
#print axioms pilot
end FM06.Dyadic

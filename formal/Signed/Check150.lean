import Signed.Data150

namespace FractionalCurvature.Arith.C150
set_option maxRecDepth 8192
set_option maxHeartbeats 20000000

theorem exact_powers : powers 150 f = true := by decide +kernel
theorem upper_check : upperOK f v neg hi = true := by decide +kernel
theorem lower_check : validGram f s C lo = true := by decide +kernel

#print axioms exact_powers
#print axioms upper_check
#print axioms lower_check
end FractionalCurvature.Arith.C150

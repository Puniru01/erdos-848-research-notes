import MaskCheckData848

namespace MaskCheck848

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem endpoint2 : advance 1 W1 = W2 := by decide +kernel

#print axioms endpoint2

end MaskCheck848

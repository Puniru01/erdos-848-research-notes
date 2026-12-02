import MaskCheckData848

namespace MaskCheck848

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem endpoint1 : advance 0 W0 = W1 := by decide +kernel

#print axioms endpoint1

end MaskCheck848

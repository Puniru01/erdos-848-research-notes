import MaskCheckData848

namespace MaskCheck848

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem endpoint16 : advance 15 W15 = W16 := by decide +kernel

#print axioms endpoint16

end MaskCheck848

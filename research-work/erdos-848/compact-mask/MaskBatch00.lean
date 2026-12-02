import MaskCheckData848

namespace MaskCheck848

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem endpoint1 : advance 0 W0 = W1 := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem endpoint2 : advance 1 W1 = W2 := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem endpoint3 : advance 2 W2 = W3 := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem endpoint4 : advance 3 W3 = W4 := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem endpoint5 : advance 4 W4 = W5 := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem endpoint6 : advance 5 W5 = W6 := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem endpoint7 : advance 6 W6 = W7 := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem endpoint8 : advance 7 W7 = W8 := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem endpoint9 : advance 8 W8 = W9 := by decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem endpoint10 : advance 9 W9 = W10 := by decide +kernel

#print axioms endpoint1

#print axioms endpoint2

#print axioms endpoint3

#print axioms endpoint4

#print axioms endpoint5

#print axioms endpoint6

#print axioms endpoint7

#print axioms endpoint8

#print axioms endpoint9

#print axioms endpoint10

end MaskCheck848

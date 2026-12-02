import DensePeriods

namespace Erdos848Coverage.Dense

set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem checkedGroup0 : denseSpan 0 200 = true := by decide +kernel
theorem checkedGroup1 : denseSpan 200 200 = true := by decide +kernel
theorem checkedGroup2 : denseSpan 400 200 = true := by decide +kernel
theorem checkedGroup3 : denseSpan 600 200 = true := by decide +kernel
theorem checkedGroup4 : denseSpan 800 200 = true := by decide +kernel
theorem checkedGroup5 : denseSpan 1000 200 = true := by decide +kernel
theorem checkedGroup6 : denseSpan 1200 200 = true := by decide +kernel
theorem checkedGroup7 : denseSpan 1400 200 = true := by decide +kernel
theorem checkedGroup8 : denseSpan 1600 200 = true := by decide +kernel
theorem checkedGroup9 : denseSpan 1800 200 = true := by decide +kernel

end Erdos848Coverage.Dense

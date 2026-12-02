import MaskAdvance848
import MaskEnd001
import FullCoverage

namespace Erdos848R1H1

theorem coloring_first_50000 : ∀ n ≤ 50000, ColoringOK n := by
  have cover : FullMaskCover := fun _ hj => Erdos848Coverage.global_mask_covers hj
  have z : Upto 25 MaskCheck848.W0 := start
  exact (advance_first cover z MaskCheck848.endpoint1 (List.cons_ne_nil _ _)).2

#print axioms coloring_first_50000

end Erdos848R1H1

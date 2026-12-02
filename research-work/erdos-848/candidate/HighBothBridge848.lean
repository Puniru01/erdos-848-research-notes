import High1Port848

namespace High2848

theorem OMA.solution : OMA.R_Erdos848_erdos_848_R1_H2_R1_H2_R1.H2 := by
  intro N hN
  dsimp only
  intro b b' hb h7 hb' h18
  have hcut : (160000000 : ℕ) ≤ 2 ^ 2300 := by decide +kernel
  have hn := hcut.trans hN
  exact High1848.CrossedResidue.crossed hn
    (Finset.mem_Icc.mp hb.1).2 h7 (Finset.mem_Icc.mp hb'.1).2 h18

end High2848

import MaskCoverage
import LargeCertificate
import SmallSieve848
import PackedMarks848
import MarkBytes
import HotCertificate

namespace Erdos848Coverage

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem checked_remaining :
    SmallSieve848.smallRoots.all (fun t => hotPairs.contains t || checkPair 5000000 ordinaryMark t) = true := by
  decide +kernel

private theorem checked_roots :
    SmallSieve848.smallRoots.all (checkPair 5000000 ordinaryMark) = true := by
  apply List.all_eq_true.mpr
  intro t ht
  have h := List.all_eq_true.mp checked_remaining t ht
  change (hotPairs.contains t || checkPair 5000000 ordinaryMark t) = true at h
  simp only [Bool.or_eq_true, List.contains_iff_mem] at h
  exact h.elim (fun hhot => List.all_eq_true.mp hot_pairs_checked t hhot) id

set_option maxRecDepth 100000 in
private theorem checked_exceptions :
    Erdos848Farey.exceptional.all (visit 5000000 ordinaryMark) = true := by decide +kernel

theorem global_mask_covers {j : ℕ} (hj : j < 20000) :
    Masked848.MaskCovers (fun x => Squarefree (x*x+1)) (250*j) 250
      (Masked848.decodeMask (Masked848.packedAt j)) := by
  intro i hi h7 h18 hclear
  apply safe_of_checked_tables (@SmallSieve848.small_square_covered) (@Erdos848Farey.large_square_exception)
    checked_roots checked_exceptions (by omega) (by omega) h7 h18
  have heq : 250*j+i+1-1 = i+250*j := by omega
  have hd : (i+250*j)/250 = j := by omega
  have hm : (i+250*j)%250 = i := by omega
  simp only [ordinaryMark, heq, hd, hm]
  by_contra! hhit
  have hmarked := occursByte_marks hhit
  exact Bool.noConfusion (hclear.symm.trans hmarked)

#print axioms global_mask_covers

end Erdos848Coverage

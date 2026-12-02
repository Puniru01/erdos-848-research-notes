import MaskCoverage
import LargeCertificate
import MarkBytes
import DenseSound
import ColdCheck

namespace Erdos848Coverage

set_option maxRecDepth 20000 in
private theorem checked_exceptions :
    Erdos848Farey.exceptional.all (visit 5000000 ordinaryMark) = true := by decide +kernel

theorem global_mask_covers {j : ℕ} (hj : j < 20000) :
    Masked848.MaskCovers (fun x => Squarefree (x*x+1)) (250*j) 250
      (Masked848.decodeMask (Masked848.packedAt j)) := by
  intro i hi h7 h18 hclear
  have hx : 250*j+i+1 ≤ 5000000 := by omega
  have heq : 250*j+i+1-1 = i+250*j := by omega
  have hd : (i+250*j)/250 = j := by omega
  have hm : (i+250*j)%250 = i := by omega
  have hbyte : ordinaryMark (250*j+i+1) = false := by
    simp only [ordinaryMark, heq, hd, hm]
    by_contra! hhit
    have htrue : occursByte (Masked848.packedAt j) i 250 = true := by
      cases h : occursByte (Masked848.packedAt j) i 250 <;> simp_all
    have hmarked := occursByte_marks htrue
    exact Bool.noConfusion (hclear.symm.trans hmarked)
  have hmiss : visit 5000000 ordinaryMark (250*j+i+1) ≠ true := by
    simp [visit, Nat.not_lt.mpr hx, h7, h18, hbyte]
  refine Nat.squarefree_iff_prime_squarefree.mpr fun p hp hdvd => ?_
  by_cases hsmall : p≤100000
  · obtain ⟨r,hr,hmod⟩ := SmallSieve848.small_square_covered hp hsmall hdvd
    have checked := List.all_eq_true.mp checked_cold _ hr
    change (Dense.roots.contains (p,r) || checkPair 5000000 ordinaryMark (p,r)) = true at checked
    simp only [Bool.or_eq_true, List.contains_iff_mem] at checked
    rcases checked with hhot | hcold
    · exact Bool.noConfusion (hclear.symm.trans (Dense.root_stored hhot hj hi h7 h18 hmod))
    · exact hmiss (pair_covered hcold hx hmod)
  · have he := Erdos848Farey.large_square_exception (by omega) hx (by omega) hdvd
    exact hmiss (List.all_eq_true.mp checked_exceptions _ he)

#print axioms global_mask_covers

end Erdos848Coverage

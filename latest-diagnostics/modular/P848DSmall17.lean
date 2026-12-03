import P848DSmall16
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Combinatorics.Enumerative.InclusionExclusion
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Int.ModEq
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Count
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.NumberTheory.PrimesCongruentOne
import Mathlib.NumberTheory.Primorial
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Zify

namespace Small848
section

namespace Erdos848Coverage

set_option maxRecDepth 20000 in
theorem checked_exceptions :
    Erdos848Farey.exceptional.all (visit 5000000 ordinaryMark) = true := by decide +kernel

theorem global_mask_covers {j : ℕ} (hj : j < 20000) :
    Masked848.MaskCovers (fun x => Squarefree (x*x+1)) (250*j) 250
      (Masked848.decodeMask (Masked848.packedAt j)) := by
  intro i hi h7 h18 hclear
  have hx : 250*j+i+1 ≤ 5000000 := by omega
  have heq : 250*j+i+1-1 = i+250*j := by omega
  have hd : (i+250*j)/250 = j := by omega
  have hm : (i+250*j) % 250 = i := by omega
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

end Erdos848Coverage

end


end Small848

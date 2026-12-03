import P848DSmall08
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

theorem among_three {m s r : Nat} (hs : s < 3*m) (h : s % m=r) :
    s=r ∨ s=r+m ∨ s=r+2*m := by
  by_cases h1 : s<m
  · left
    simpa only [Nat.mod_eq_of_lt h1] using h
  rw [Nat.mod_eq_sub_mod (by omega : s ≥ m)] at h
  by_cases h2 : s-m<m
  · rw [Nat.mod_eq_of_lt h2] at h
    omega
  rw [Nat.mod_eq_sub_mod (by omega : s-m ≥ m),
    Nat.mod_eq_of_lt (by omega : s-m-m<m)] at h
  omega

def periodicRoot (m r : Nat) : Nat := (2^r ||| 2^(r+m)) ||| 2^(r+2*m)

theorem periodicRoot_marks {m r base i : Nat} (hm : 125 ≤ m) (hi : i<250)
    (hr : (base+i+1) % m = r) :
    ((periodicRoot m r) >>> ((base+1) % m)).testBit i = true := by
  have hs : (base+1) % m+i < 3*m := by have := Nat.mod_lt (base+1) (by omega : 0<m); omega
  have hmod : ((base+1) % m+i) % m = r := by
    rw [Nat.mod_add_mod, show base+1+i = base+i+1 by omega]
    exact hr
  have h := among_three hs hmod
  simp only [Nat.testBit_shiftRight, periodicRoot, Nat.testBit_or, Nat.testBit_two_pow,
    Bool.or_eq_true, decide_eq_true_eq]
  omega

def shiftedPeriod (m r base : Nat) : Nat :=
  (periodicRoot m r ||| periodicRoot m (m-r)) >>> ((base+1) % m)

theorem shiftedPeriod_marks {m r base i : Nat} (hm : 125 ≤ m) (hi : i<250)
    (hr : (base+i+1) % m = r ∨ (base+i+1) % m = m-r) :
    (shiftedPeriod m r base).testBit i = true := by
  simp only [shiftedPeriod, Nat.testBit_shiftRight, Nat.testBit_or, Bool.or_eq_true]
  rcases hr with h | h
  · exact Or.inl (by simpa only [Nat.testBit_shiftRight] using periodicRoot_marks hm hi h)
  · exact Or.inr (by simpa only [Nat.testBit_shiftRight] using periodicRoot_marks hm hi h)

end Erdos848Coverage

end


end Small848

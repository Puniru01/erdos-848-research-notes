import P848DSmall07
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

theorem occursByte_marks {p i n : ℕ} (h : occursByte p i n = true) :
    (Masked848.decodeAux p n).testBit i = true := by
  induction n generalizing p with
  | zero => simp [occursByte] at h
  | succ n ih =>
    by_cases hz : p=0
    · simp [occursByte,hz] at h
    · have h' : p % 256-1=i ∨ occursByte (p >>> 8) i n = true := by
        simpa [occursByte,hz] using h
      have hn : (p==0) = false := by simpa using hz
      simp only [Masked848.decodeAux, hn, Bool.false_eq_true, ite_false,
        Nat.testBit_or, Bool.or_eq_true]
      rcases h' with hbyte | hrest
      · left
        rw [hbyte]
        simp [Nat.testBit_shiftLeft]
      · exact Or.inr (ih hrest)

end Erdos848Coverage

end


end Small848

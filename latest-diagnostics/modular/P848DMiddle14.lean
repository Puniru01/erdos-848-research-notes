import P848DMiddle13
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

namespace Middle848
open scoped BigOperators Finset Nat.Prime
namespace OMA.P_Erdos848_R1_H2_R1_H1
open Finset
lemma primesLE_3162_le : (Nat.primesLE 3162).card ≤ 446 := by
  have hchk : (List.range 3162).countP isPrimeCand32k ≤ 446 := by decide +kernel
  have hsub : Nat.primesLE 3162 ⊆ ((List.range 3162).filter isPrimeCand32k).toFinset := fun p hp => by
    have ⟨hle, hpr⟩ := Nat.mem_primesLE.mp hp
    have hne : p ≠ 3162 := fun h => not_prime_even_gt2 ⟨1581, by norm_num⟩ (by norm_num) (h ▸ hpr)
    exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), prime_imp_isPrimeCand32k hpr⟩)
  calc (Nat.primesLE 3162).card
      ≤ (((List.range 3162).filter isPrimeCand32k).toFinset).card := Finset.card_le_card hsub
    _ ≤ ((List.range 3162).filter isPrimeCand32k).length := List.toFinset_card_le _
    _ = (List.range 3162).countP isPrimeCand32k := (List.countP_eq_length_filter ..).symm
    _ ≤ 446 := hchk


end OMA.P_Erdos848_R1_H2_R1_H1

end Middle848

import P848DSmall19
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

namespace Erdos848R1H1

theorem masked_upto_next {n w w'} (hu : Upto n w) (hn : Inv (n + 1) w') :
    Upto (n + 1) w' := by
  refine ⟨hn, fun x hx => ?_⟩
  by_cases h : x ≤ n
  · exact hu.2 x h
  · have eq : x = n + 1 := by omega
    rw [eq]
    obtain ⟨f, hf⟩ := hn
    exact good_coloring hf

theorem maskedRules : Masked848.Rules Upto (fun v => Squarefree (v * v + 1)) insOth pushNew place18 where
  insertEmpty _ := rfl
  pushEmpty _ := rfl
  placeEmpty _ := rfl
  skipOk {n w} h7 hs hu := by
    apply masked_upto_next hu
    obtain ⟨f, classes, length, covers⟩ := hu.1
    refine ⟨f, fun p hp => clsOK_mono (by omega) (classes p hp), by omega, ?_⟩
    intro x hx hx' hns
    by_cases eq : x = n + 1
    · subst x; exact absurd hs hns
    · exact covers x hx (by omega) hns
  insertOk {n w} hn h7 hu hne := masked_upto_next hu (ext_inv (insOth_ok hn rfl hne) hu.1 h7)
  pushOk := pushNew_upto
  placeOk := place18_upto

theorem packed_coloring {base : Nat} {blocks : List Nat} {w w' : Masked848.Rows}
    (hb : base % 25 = 0) (hle : base + 250 * blocks.length ≤ 5000000)
    (hc : Masked848.PackedCovers (fun v => Squarefree (v * v + 1)) base blocks)
    (hu : Upto base w) (he : Masked848.runPacked insOth pushNew place18 w base blocks = w')
    (hne : w' ≠ []) : Upto (base + 250 * blocks.length) w' := by
  subst w'
  exact Masked848.runPacked_ok maskedRules hb hle hc hu hne

end Erdos848R1H1

end


end Small848

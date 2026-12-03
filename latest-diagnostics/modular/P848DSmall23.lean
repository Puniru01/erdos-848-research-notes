import P848DSmall22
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

open Masked848

theorem samePair (n : Nat) : MaskCheck848.fastSqPair n = fastSqPair n := rfl

theorem sameCmp (v : Nat) (xs : List Nat) : MaskCheck848.cmp v xs = cmp v xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [MaskCheck848.cmp, cmp, samePair, ih]
    cases fastSqPair (x * v + 1) <;> rfl

theorem sameSwap (v : Nat) (xs : List Nat) (w : Rows) :
    MaskCheck848.swap18 v xs w = swap18 v xs w := by
  induction w with
  | nil => rfl
  | cons a t ih =>
    obtain ⟨e, c⟩ := a
    simp only [MaskCheck848.swap18, swap18, sameCmp, ih]
    cases swap18 v xs t with
    | mk f r => cases f <;> cases Nat.beq e 0 <;> cases cmp e xs <;> cases cmp v c <;> rfl

theorem sameIns : MaskCheck848.insOth = insOth := by
  funext v w
  induction w with
  | nil => rfl
  | cons a t ih =>
    obtain ⟨e, c⟩ := a
    simp only [MaskCheck848.insOth, insOth, samePair, sameCmp, ih]
    cases insOth v t <;> cases Nat.beq e 0 <;> cases fastSqPair (e * v + 1) <;> cases cmp v c <;> rfl

theorem samePush : MaskCheck848.pushNew = pushNew := rfl

theorem samePlace : MaskCheck848.place18 = place18 := by
  funext v w
  cases w with
  | nil => rfl
  | cons a t =>
    obtain ⟨e, c⟩ := a
    cases e with
    | succ e => rfl
    | zero =>
      simp only [MaskCheck848.place18, place18, sameCmp, sameSwap]
      cases swap18 v c t with
      | mk f r => cases f <;> cases cmp v c <;> rfl

def FullMaskCover : Prop :=
  ∀ j, j < 20000 → MaskCovers (fun v => Squarefree (v * v + 1)) (250 * j) 250 (decodeMask (packedAt j))

theorem advance_first (h : FullMaskCover) {w w' : Rows}
    (u : Upto 25 w) (he : MaskCheck848.advance 0 w = w') (hne : w' ≠ []) : Upto 50000 w' := by
  subst w'
  simp only [MaskCheck848.advance, if_pos rfl, sameIns, samePush, samePlace] at hne ⊢
  exact startMaskedOk (pack := packedAt) (w := w) maskedRules (fun j hj => h j hj) u hne

theorem advance_next (h : FullMaskCover) {i : Nat} {w w' : Rows}
    (h0 : i ≠ 0) (hi : i < 100) (u : Upto (50000 * i) w)
    (he : MaskCheck848.advance i w = w') (hne : w' ≠ []) : Upto (50000 * (i + 1)) w' := by
  subst w'
  simp only [MaskCheck848.advance, if_neg h0, sameIns, samePush, samePlace] at hne ⊢
  exact nextMaskedOk (pack := packedAt) (w := w) maskedRules (fun j hj => h j hj) hi u hne

end Erdos848R1H1

end


end Small848

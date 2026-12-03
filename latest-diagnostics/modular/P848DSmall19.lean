import P848DSmall18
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

namespace Masked848

structure Rules (upto : Nat → Rows → Prop) (safe : Nat → Prop) (ins push place : Step) where
  insertEmpty : ∀ v, ins v [] = []
  pushEmpty : ∀ v, push v [] = []
  placeEmpty : ∀ v, place v [] = []
  skipOk {n w} : (n + 1) % 25 ≠ 7 → safe (n + 1) → upto n w → upto (n + 1) w
  insertOk {n w} : n + 1 ≤ 5000000 → (n + 1) % 25 ≠ 7 → upto n w →
    ins (n + 1) w ≠ [] → upto (n + 1) (ins (n + 1) w)
  pushOk {n w} : (n + 1) % 25 = 7 → upto n w → push (n + 1) w ≠ [] →
    upto (n + 1) (push (n + 1) w)
  placeOk {n w} : n + 1 ≤ 5000000 → (n + 1) % 25 ≠ 7 → upto n w →
    place (n + 1) w ≠ [] → upto (n + 1) (place (n + 1) w)

def nextRow (ins push place : Step) (base mask i : Nat) (w : Rows) : Rows :=
  let v := base + i + 1
  if i = 6 then push v w
  else if i = 17 then place v w
  else markedStep ins v (mask.testBit i) w

def walk (ins push place : Step) (base mask : Nat) (w : Rows) (i : Nat) : Nat → Rows
  | 0 => w
  | k + 1 => walk ins push place base mask (nextRow ins push place base mask i w) (i + 1) k

theorem unroll (ins push place : Step) (base mask : Nat) (w : Rows) :
    maskWord ins push place base mask w = walk ins push place base mask w 0 25 := rfl

theorem next_empty (h : Rules upto safe ins push place) :
    nextRow ins push place base mask i [] = [] := by
  unfold nextRow
  split
  · apply h.pushEmpty
  split
  · apply h.placeEmpty
  cases mask.testBit i with
  | false => rfl
  | true => apply h.insertEmpty

theorem walk_empty (h : Rules upto safe ins push place) :
    ∀ i k, walk ins push place base mask [] i k = [] := by
  intro i k
  induction k generalizing i with
  | zero => rfl
  | succ k ih => simp only [walk, next_empty h, ih]

theorem next_ok (h : Rules upto safe ins push place)
    (hb : base % 25 = 0) (hi : i < 25) (hle : base + i + 1 ≤ 5000000)
    (hc : MaskCovers safe base 25 mask) (hu : upto (base + i) w)
    (hne : nextRow ins push place base mask i w ≠ []) :
    upto (base + i + 1) (nextRow ins push place base mask i w) := by
  unfold nextRow at hne ⊢
  dsimp only at hne ⊢
  by_cases h6 : i = 6
  · simp only [h6, if_true] at hne hu ⊢
    exact h.pushOk (by omega) hu hne
  simp only [h6, if_false] at hne ⊢
  by_cases h17 : i = 17
  · simp only [h17, if_true] at hu hne hle ⊢
    exact h.placeOk hle (by omega) hu hne
  simp only [h17, if_false] at hne ⊢
  cases e : mask.testBit i with
  | false => exact h.skipOk (by omega) (hc i hi (by omega) (by omega) e) hu
  | true =>
    have hne' : ins (base + i + 1) w ≠ [] := by simpa only [e, markedStep] using hne
    exact h.insertOk hle (by omega) hu hne'

theorem walk_ok (h : Rules upto safe ins push place) (hb : base % 25 = 0)
    (hc : MaskCovers safe base 25 mask) {i k : Nat} {w : Rows}
    (hi : i + k ≤ 25) (hle : base + i + k ≤ 5000000) (hu : upto (base + i) w)
    (hne : walk ins push place base mask w i k ≠ []) :
    upto (base + i + k) (walk ins push place base mask w i k) := by
  induction k generalizing i w with
  | zero => exact hu
  | succ k ih =>
    let next := nextRow ins push place base mask i w
    change walk ins push place base mask next (i + 1) k ≠ [] at hne
    have hnext : next ≠ [] := by
      intro e
      rw [e, walk_empty h] at hne
      exact hne rfl
    have hu' := next_ok h hb (by omega : i < 25) (by omega) hc hu hnext
    have hcast : upto (base + (i + 1)) next := by simpa only [Nat.add_assoc] using hu'
    have out := ih (i := i + 1) (w := next) (by omega) (by omega) hcast hne
    exact (show base + (i + 1) + k = base + i + (k + 1) by omega) ▸ out

theorem maskWord_empty (h : Rules upto safe ins push place) :
    maskWord ins push place base mask [] = [] := by
  rw [unroll, walk_empty h]

theorem maskWord_ok (h : Rules upto safe ins push place) (hb : base % 25 = 0)
    (hle : base + 25 ≤ 5000000) (hc : MaskCovers safe base 25 mask) (hu : upto base w)
    (hne : maskWord ins push place base mask w ≠ []) : upto (base + 25) (maskWord ins push place base mask w) := by
  rw [unroll] at hne ⊢
  exact walk_ok h hb hc (by decide : 0 + 25 ≤ 25) hle hu hne

theorem headCovers (h : MaskCovers safe base (25 * (k + 1)) mask) :
    MaskCovers safe base 25 (mask % (2 ^ 25)) := by
  intro i hi h7 h18 e
  rw [Nat.testBit_mod_two_pow] at e
  have e' : mask.testBit i = false := by simpa only [hi, decide_true, Bool.true_and] using e
  exact h i (by omega) h7 h18 e'

theorem tailCovers (h : MaskCovers safe base (25 * (k + 1)) mask) :
    MaskCovers safe (base + 25) (25 * k) (mask >>> 25) := by
  intro i hi h7 h18 e
  rw [Nat.testBit_shiftRight] at e
  have eqn : base + 25 + i + 1 = base + (25 + i) + 1 := by omega
  rw [eqn] at h7 h18 ⊢
  exact h (25 + i) (by omega) h7 h18 e

theorem runMask_empty (h : Rules upto safe ins push place) :
    ∀ k base mask, runMask25 ins push place [] base k mask = [] := by
  intro k
  induction k with
  | zero => intros; rfl
  | succ k ih => intro base mask; simp only [runMask25, maskWord_empty h, ih]

theorem runMask25_ok (h : Rules upto safe ins push place) {base k mask : Nat} {w : Rows}
    (hb : base % 25 = 0) (hle : base + 25 * k ≤ 5000000)
    (hc : MaskCovers safe base (25 * k) mask) (hu : upto base w)
    (hne : runMask25 ins push place w base k mask ≠ []) :
    upto (base + 25 * k) (runMask25 ins push place w base k mask) := by
  induction k generalizing base mask w with
  | zero => simpa only [Nat.mul_zero, Nat.add_zero, runMask25] using hu
  | succ k ih =>
    let next := maskWord ins push place base (mask % (2 ^ 25)) w
    change runMask25 ins push place next (base + 25) k (mask >>> 25) ≠ [] at hne
    have hnext : next ≠ [] := by
      intro e
      rw [e, runMask_empty h] at hne
      exact hne rfl
    have hu' : upto (base + 25) next := maskWord_ok h hb (by omega) (headCovers hc) hu hnext
    have out := ih (base := base + 25) (mask := mask >>> 25) (w := next)
      (by omega) (by omega) (tailCovers hc) hu' hne
    exact (show base + 25 + 25 * k = base + 25 * (k + 1) by omega) ▸ out

theorem runPacked_nil (h : Rules upto safe ins push place) :
    ∀ ps base, runPacked ins push place [] base ps = [] := by
  intro ps
  induction ps with
  | nil => intros; rfl
  | cons p ps ih => intro base; simp only [runPacked, runMask_empty h, ih]

set_option maxRecDepth 4096 in
theorem runPacked_ok (h : Rules upto safe ins push place) {base : Nat} {ps : List Nat} {w : Rows}
    (hb : base % 25 = 0) (hle : base + 250 * ps.length ≤ 5000000)
    (hc : PackedCovers safe base ps) (hu : upto base w)
    (hne : runPacked ins push place w base ps ≠ []) :
    upto (base + 250 * ps.length) (runPacked ins push place w base ps) := by
  induction ps generalizing base w with
  | nil => simpa only [List.length_nil, Nat.mul_zero, Nat.add_zero, runPacked] using hu
  | cons p ps ih =>
    let next := runMask25 ins push place w base 10 (decodeMask p)
    change runPacked ins push place next (base + 250) ps ≠ [] at hne
    have hnext : next ≠ [] := by
      intro e
      rw [e, runPacked_nil h] at hne
      exact hne rfl
    simp only [List.length_cons] at hle ⊢
    have hu' : upto (base + 250) next := runMask25_ok h hb (by omega) hc.1 hu hnext
    have out := ih (base := base + 250) (w := next) (by omega) (by omega) hc.2 hu' hne
    exact (show base + 250 + 250 * ps.length = base + 250 * (ps.length + 1) by omega) ▸ out

end Masked848

end


end Small848

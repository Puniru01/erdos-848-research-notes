import P848DSmall20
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

def blocksFrom (pack : Nat → Nat) (j : Nat) : Nat → List Nat
  | 0 => []
  | n + 1 => pack j :: blocksFrom pack (j + 1) n

theorem blocksFrom_length (pack : Nat → Nat) : ∀ j n, (blocksFrom pack j n).length = n := by
  intro j n
  induction n generalizing j with
  | zero => rfl
  | succ n ih => simp [blocksFrom, ih]

theorem packedCoversFrom {safe : Nat → Prop} {pack : Nat → Nat}
    (cover : ∀ j, j < 20000 → MaskCovers safe (250 * j) 250 (decodeMask (pack j)))
    {j n : Nat} (last : j + n ≤ 20000) :
    PackedCovers safe (250 * j) (blocksFrom pack j n) := by
  induction n generalizing j with
  | zero => trivial
  | succ n ih =>
    refine ⟨cover j (by omega), ?_⟩
    rw [show 250 * j + 250 = 250 * (j + 1) by omega]
    exact ih (by omega)

theorem skip_first_25 {safe : Nat → Prop} {mask : Nat} (h : MaskCovers safe 0 250 mask) :
    MaskCovers safe 25 225 (mask >>> 25) := by
  intro i hi h7 h18 e
  rw [Nat.testBit_shiftRight] at e
  simpa only [Nat.zero_add] using
    h (25 + i) (by omega) (by simpa only [Nat.zero_add] using h7) (by simpa only [Nat.zero_add] using h18) e

theorem startMaskedOk (rules : Rules upto safe ins push place) {pack : Nat → Nat}
    (cover : ∀ j, j < 20000 → MaskCovers safe (250 * j) 250 (decodeMask (pack j)))
    (hu : upto 25 w)
    (hne : runPacked ins push place
      (runMask25 ins push place w 25 9 (decodeMask (pack 0) >>> 25)) 250 (blocksFrom pack 1 199) ≠ []) :
    upto 50000 (runPacked ins push place
      (runMask25 ins push place w 25 9 (decodeMask (pack 0) >>> 25)) 250 (blocksFrom pack 1 199)) := by
  let first := runMask25 ins push place w 25 9 (decodeMask (pack 0) >>> 25)
  have nonempty : first ≠ [] := by
    intro z
    change runPacked ins push place first 250 (blocksFrom pack 1 199) ≠ [] at hne
    rw [z, runPacked_nil rules] at hne
    exact hne rfl
  have u250 : upto 250 first := runMask25_ok rules (by decide) (by decide)
    (skip_first_25 (cover 0 (by decide))) hu nonempty
  have total := runPacked_ok rules (base := 250) (ps := blocksFrom pack 1 199) (by decide)
    (by rw [blocksFrom_length]; decide) (packedCoversFrom cover (j := 1) (n := 199) (by decide)) u250 hne
  simpa only [blocksFrom_length] using total

theorem nextMaskedOk (rules : Rules upto safe ins push place) {pack : Nat → Nat}
    (cover : ∀ j, j < 20000 → MaskCovers safe (250 * j) 250 (decodeMask (pack j)))
    {i : Nat} (hi : i < 100) (hu : upto (50000 * i) w)
    (hne : runPacked ins push place w (50000 * i) (blocksFrom pack (200 * i) 200) ≠ []) :
    upto (50000 * (i + 1)) (runPacked ins push place w (50000 * i) (blocksFrom pack (200 * i) 200)) := by
  have hcov := packedCoversFrom cover (j := 200 * i) (n := 200) (by omega)
  rw [show 250 * (200 * i) = 50000 * i by omega] at hcov
  have u := runPacked_ok rules (by omega) (by rw [blocksFrom_length]; omega) hcov hu hne
  rw [blocksFrom_length, show 50000 * i + 250 * 200 = 50000 * (i + 1) by omega] at u
  exact u

end Masked848

end


end Small848

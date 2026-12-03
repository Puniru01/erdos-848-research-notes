import P848DSmall06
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

abbrev Rows := List (Nat × List Nat)
abbrev Step := Nat → Rows → Rows

def decodeAux (packed : Nat) : Nat → Nat
  | 0 => 0
  | f + 1 =>
    if packed == 0 then 0
    else (1 <<< (packed % 256 - 1)) ||| decodeAux (packed >>> 8) f

def decodeMask (packed : Nat) : Nat := decodeAux packed 250

def markedStep (ins : Step) (v : Nat) (bit : Bool) (w : Rows) : Rows :=
  match bit with
  | false => w
  | true => ins v w

def maskWord (ins push place : Step) (base word : Nat) (w : Rows) : Rows :=
  let w := markedStep ins (base + 1) (word.testBit 0) w
  let w := markedStep ins (base + 2) (word.testBit 1) w
  let w := markedStep ins (base + 3) (word.testBit 2) w
  let w := markedStep ins (base + 4) (word.testBit 3) w
  let w := markedStep ins (base + 5) (word.testBit 4) w
  let w := markedStep ins (base + 6) (word.testBit 5) w
  let w := push (base + 7) w
  let w := markedStep ins (base + 8) (word.testBit 7) w
  let w := markedStep ins (base + 9) (word.testBit 8) w
  let w := markedStep ins (base + 10) (word.testBit 9) w
  let w := markedStep ins (base + 11) (word.testBit 10) w
  let w := markedStep ins (base + 12) (word.testBit 11) w
  let w := markedStep ins (base + 13) (word.testBit 12) w
  let w := markedStep ins (base + 14) (word.testBit 13) w
  let w := markedStep ins (base + 15) (word.testBit 14) w
  let w := markedStep ins (base + 16) (word.testBit 15) w
  let w := markedStep ins (base + 17) (word.testBit 16) w
  let w := place (base + 18) w
  let w := markedStep ins (base + 19) (word.testBit 18) w
  let w := markedStep ins (base + 20) (word.testBit 19) w
  let w := markedStep ins (base + 21) (word.testBit 20) w
  let w := markedStep ins (base + 22) (word.testBit 21) w
  let w := markedStep ins (base + 23) (word.testBit 22) w
  let w := markedStep ins (base + 24) (word.testBit 23) w
  markedStep ins (base + 25) (word.testBit 24) w

def runMask25 (ins push place : Step) (w : Rows) (base : Nat) : Nat → Nat → Rows
  | 0, _ => w
  | k + 1, mask =>
    runMask25 ins push place (maskWord ins push place base (mask % (2 ^ 25)) w)
      (base + 25) k (mask >>> 25)

def runPacked (ins push place : Step) (w : Rows) (base : Nat) : List Nat → Rows
  | [] => w
  | p :: ps =>
    runPacked ins push place (runMask25 ins push place w base 10 (decodeMask p)) (base + 250) ps

def MaskCovers (safe : Nat → Prop) (base count mask : Nat) : Prop :=
  ∀ i, i < count → (base + i + 1) % 25 ≠ 7 → (base + i + 1) % 25 ≠ 18 →
    mask.testBit i = false → safe (base + i + 1)

def PackedCovers (safe : Nat → Prop) (base : Nat) : List Nat → Prop
  | [] => True
  | p :: ps => MaskCovers safe base 250 (decodeMask p) ∧ PackedCovers safe (base + 250) ps

end Masked848

end


end Small848

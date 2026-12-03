import P848DMiddle53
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
lemma root_tag_mod25 {d p q : ℕ} (hp : (d * p ^ 2) % 25 = 2) (hq : (d * q ^ 2) % 25 = 2)
    (htag : (p % 25 ≤ 12) = (q % 25 ≤ 12)) : p ≡ q [MOD 25] := by
  have hfin : ∀ a x y : Fin 25, (a.val * x.val ^ 2) % 25 = 2 → (a.val * y.val ^ 2) % 25 = 2 →
      (x.val ≤ 12) = (y.val ≤ 12) → x = y := by decide +kernel
  have hr (z : ℕ) : ((d % 25) * (z % 25) ^ 2) % 25 = (d * z ^ 2) % 25 := by
    rw [Nat.mul_mod d, Nat.pow_mod z]; simp [Nat.mul_mod]
  have hEq := hfin ⟨d % 25, Nat.mod_lt _ (by decide)⟩ ⟨p % 25, Nat.mod_lt _ (by decide)⟩
    ⟨q % 25, Nat.mod_lt _ (by decide)⟩ ((hr p).trans hp) ((hr q).trans hq) htag
  exact congrArg Fin.val hEq


end OMA.P_Erdos848_R1_H2_R1_H1

end Middle848

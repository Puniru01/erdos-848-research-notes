import P848DMiddle18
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
lemma sum_inv_sq_ge11_le (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ 11 ≤ p) :
    ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 317 / 10000 := by
  let P1 := P.filter (fun p => p ≤ 400)
  let P2 := P.filter (fun p => ¬ p ≤ 400)
  have hsplit : ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2 =
      (∑ p ∈ P1, (1 : ℝ) / (p : ℝ) ^ 2) + (∑ p ∈ P2, (1 : ℝ) / (p : ℝ) ^ 2) :=
    (Finset.sum_filter_add_sum_filter_not P (fun p => p ≤ 400) _).symm
  have h1 : ∑ p ∈ P1, (1 : ℝ) / (p : ℝ) ^ 2 ≤ (30369976 : ℝ) / 1000000000 := by
    apply sum_inv_sq_list_nat_le (L := primes400.filter (fun p => 11 ≤ p))
    · decide +kernel
    · intro p hp; have := (List.mem_filter.mp hp).2; simp at this; omega
    · decide +kernel
    · intro p hp
      have ⟨hm, hle⟩ := Finset.mem_filter.mp hp
      exact List.mem_filter.mpr ⟨prime_le_400_mem (hP p hm).1 hle, decide_eq_true (hP p hm).2⟩
  have h2 : ∑ p ∈ P2, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 1 / 796 :=
    sum_inv_sq_odd_ge_401 P2 fun p hp => ⟨(hP p (Finset.mem_filter.mp hp).1).1, by have := (Finset.mem_filter.mp hp).2; omega⟩
  rw [hsplit]; linarith


end OMA.P_Erdos848_R1_H2_R1_H1

end Middle848

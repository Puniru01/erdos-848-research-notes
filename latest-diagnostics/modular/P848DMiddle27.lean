import P848DMiddle26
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
lemma sum_inv_sq_1mod4_le400_le (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ p % 4 = 1 ∧ 13 ≤ p ∧ p ≤ 400) :
    ∑ p ∈ P, (2 : ℝ) / (p : ℝ) ^ 2 ≤ 273 / 10000 := by
  have h1 : ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2 ≤ (13639021 : ℝ) / 1000000000 := by
    apply sum_inv_sq_list_nat_le (L := primes400.filter (fun p => p % 4 == 1 && 13 ≤ p))
    · decide +kernel
    · intro p hp
      have hchk : (primes400.filter (fun x => x % 4 == 1 && 13 ≤ x)).all (fun x => 0 < x) = true := by decide +kernel
      exact of_decide_eq_true (List.all_eq_true.mp hchk p hp)
    · decide +kernel
    · intro p hp
      have ⟨hpr, h4, h13, hle⟩ := hP p hp
      refine List.mem_filter.mpr ⟨prime_le_400_mem hpr hle, ?_⟩; simp [h4, h13]
  have heq : ∑ p ∈ P, (2 : ℝ) / (p : ℝ) ^ 2 = 2 * ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring
  rw [heq]; linarith


end OMA.P_Erdos848_R1_H2_R1_H1

end Middle848

import P848DMiddle17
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
lemma sum_inv_sq_list_nat_le {L : List ℕ} {B : ℕ} (hnd : L.Nodup) (hpos : ∀ p ∈ L, 0 < p)
    (hsum : (L.map (fun p => 1000000000 / (p * p) + 1)).sum ≤ B)
    {P : Finset ℕ} (hsub : ∀ p ∈ P, p ∈ L) :
    ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2 ≤ (B : ℝ) / 1000000000 := by
  have hsubF : P ⊆ L.toFinset := fun p hp => List.mem_toFinset.mpr (hsub p hp)
  have hterm : ∀ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2 ≤ ((1000000000 / (p * p) + 1 : ℕ) : ℝ) / 1000000000 := by
    intro p hp
    have hp0 : 0 < p := hpos p (hsub p hp)
    have hpp : 0 < p * p := Nat.mul_pos hp0 hp0
    have hnat : 1000000000 ≤ (1000000000 / (p * p) + 1) * (p * p) := by
      have := Nat.lt_div_mul_add hpp (a := 1000000000)
      nlinarith
    have hreal : (1000000000 : ℝ) ≤ ((1000000000 / (p * p) + 1 : ℕ) : ℝ) * (p : ℝ) ^ 2 := by
      have h1 : ((1000000000 : ℕ) : ℝ) ≤ (((1000000000 / (p * p) + 1) * (p * p) : ℕ) : ℝ) := by exact_mod_cast hnat
      rw [Nat.cast_mul, Nat.cast_mul, show (p : ℝ) * (p : ℝ) = (p : ℝ) ^ 2 by ring] at h1
      simpa using h1
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hfin_sum : ∑ p ∈ L.toFinset, (1000000000 / (p * p) + 1) ≤ B := by
    rw [List.sum_toFinset _ hnd]
    exact hsum
  have hP_sum : ∑ p ∈ P, (1000000000 / (p * p) + 1) ≤ B :=
    (Finset.sum_le_sum_of_subset hsubF).trans hfin_sum
  calc ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2
      ≤ ∑ p ∈ P, ((1000000000 / (p * p) + 1 : ℕ) : ℝ) / 1000000000 := Finset.sum_le_sum hterm
    _ = ((∑ p ∈ P, (1000000000 / (p * p) + 1) : ℕ) : ℝ) / 1000000000 := by
        rw [Nat.cast_sum, Finset.sum_div]
    _ ≤ (B : ℝ) / 1000000000 := by
        apply div_le_div_of_nonneg_right _ (by norm_num)
        exact_mod_cast hP_sum


end OMA.P_Erdos848_R1_H2_R1_H1

end Middle848

import P848DMiddle12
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
lemma stats_p13_0 : statsPow2 13 0 = (1028, 509, 46012) := by
  rw [statsPow2, show (0 : ℕ) + 2 ^ 12 = 4096 by decide, stats_p12_0, stats_p12_1]; rfl

lemma stats_p14_0 : statsPow2 14 0 = (1900, 941, 92833) := by
  have h13_1 : statsPow2 13 8192 = (872, 432, 46821) := by
    rw [statsPow2, show (8192 : ℕ) + 2 ^ 12 = 12288 by decide, stats_p12_2, stats_p12_3]; rfl
  rw [statsPow2, show (0 : ℕ) + 2 ^ 13 = 8192 by decide, stats_p13_0, h13_1]; rfl

lemma stats_p15_0 : statsPow2 15 0 = (3512, 1746, 185835) := by
  have h13_2 : statsPow2 13 16384 = (825, 414, 46854) := by
    rw [statsPow2, show (16384 : ℕ) + 2 ^ 12 = 20480 by decide, stats_p12_4, stats_p12_5]; rfl
  have h13_3 : statsPow2 13 24576 = (787, 391, 46148) := by
    rw [statsPow2, show (24576 : ℕ) + 2 ^ 12 = 28672 by decide, stats_p12_6, stats_p12_7]; rfl
  have h14_1 : statsPow2 14 16384 = (1612, 805, 93002) := by
    rw [statsPow2, show (16384 : ℕ) + 2 ^ 13 = 24576 by decide, h13_2, h13_3]; rfl
  rw [statsPow2, show (0 : ℕ) + 2 ^ 14 = 16384 by decide, stats_p14_0, h14_1]; rfl

lemma not_prime_even_gt2 {M : ℕ} (h2 : 2 ∣ M) (hgt : 2 < M) : ¬ M.Prime := by
  intro h; rcases h.eq_one_or_self_of_dvd 2 h2 with h1 | h2' <;> omega

lemma primesLE_le_of_sum {M B : ℕ} (hM : ¬ M.Prime)
    (hsum : ∑ x ∈ Finset.Ico 0 M, (statsStep x).1 = B) :
    (Nat.primesLE M).card ≤ B := by
  calc (Nat.primesLE M).card
      = ∑ _p ∈ Nat.primesLE M, 1 := Finset.card_eq_sum_ones _
    _ ≤ ∑ p ∈ Nat.primesLE M, (statsStep p).1 := by
        apply Finset.sum_le_sum; intro p hp
        simp [statsStep, prime_imp_isPrimeCand32k (Nat.mem_primesLE.mp hp).2]
    _ ≤ ∑ x ∈ Finset.Ico 0 M, (statsStep x).1 := by
        apply Finset.sum_le_sum_of_subset; intro p hp
        have ⟨hle, hpr⟩ := Nat.mem_primesLE.mp hp
        have hne : p ≠ M := fun h => hM (h ▸ hpr)
        exact Finset.mem_Ico.mpr ⟨Nat.zero_le _, by omega⟩
    _ = B := hsum

lemma primesLE_mod4_le_of_sum {M B : ℕ} (hM : ¬ M.Prime)
    (hsum : ∑ x ∈ Finset.Ico 0 M, (statsStep x).2.1 = B) :
    ((Nat.primesLE M).filter (fun p => p % 4 = 1)).card ≤ B := by
  calc ((Nat.primesLE M).filter (fun p => p % 4 = 1)).card
      = ∑ _p ∈ (Nat.primesLE M).filter (fun p => p % 4 = 1), 1 := Finset.card_eq_sum_ones _
    _ ≤ ∑ p ∈ (Nat.primesLE M).filter (fun p => p % 4 = 1), (statsStep p).2.1 := by
        apply Finset.sum_le_sum; intro p hp
        have ⟨hm, h4⟩ := Finset.mem_filter.mp hp
        simp [statsStep, prime_imp_isPrimeCand32k (Nat.mem_primesLE.mp hm).2, h4]
    _ ≤ ∑ x ∈ Finset.Ico 0 M, (statsStep x).2.1 := by
        apply Finset.sum_le_sum_of_subset; intro p hp
        have ⟨hle, hpr⟩ := Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1
        have hne : p ≠ M := fun h => hM (h ▸ hpr)
        exact Finset.mem_Ico.mpr ⟨Nat.zero_le _, by omega⟩
    _ = B := hsum


end OMA.P_Erdos848_R1_H2_R1_H1

end Middle848

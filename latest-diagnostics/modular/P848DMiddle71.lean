import P848DMiddle70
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
open scoped Classical
theorem verifiedEngine : VerifiedEngine where
  pi_32k := prime_count_32k
  pi_32k_mod4 := prime_count_32k_mod4
  pi_3162 := primesLE_3162_le
  pi_4096 := primesLE_4096_le
  pi_8192 := primesLE_8192_le
  pi_16384 := primesLE_16384_le
  pi4_4096 := primesLE_4096_mod4_le
  pi4_8192 := primesLE_8192_mod4_le
  pi4_16384 := primesLE_16384_mod4_le
  pi4_32768 := primesLE_32768_mod4_le
  pi4_wheel60 := fun hX => primesLE_mod4_gt_32768_wheel60 _ hX
  exists_prime_sq_dvd := exists_prime_sq_dvd
  not_sq_dvd_of_dvd := not_sq_dvd_of_dvd
  prime_sq_dvd_mul_add_one_iff := prime_sq_dvd_mul_add_one_iff
  card_Icc_mod_le := fun N m r => by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · by_cases hr : r = 0
      · subst hr
        have hemp : (Finset.Icc 1 N).filter (fun a => a % 0 = 0) = ∅ := by
          rw [Finset.filter_eq_empty_iff]; intro a ha; simp at ha ⊢; omega
        rw [hemp]; simp
      · have hsub : (Finset.Icc 1 N).filter (fun a => a % 0 = r) ⊆ {r} := fun a ha => by
          simp only [Finset.mem_filter, Nat.mod_zero] at ha; exact Finset.mem_singleton.mpr ha.2
        exact (Finset.card_le_card hsub).trans (by simp)
    · exact card_Icc_mod_le N m r hm
  card_Icc_mod_le_one := card_Icc_mod_le_one
  card_Icc_mod_coprime_le := fun {N m₁ m₂ r₁ r₂} hcop => by
    rcases Nat.eq_zero_or_pos m₁ with rfl | hm₁
    · simp only [Nat.coprime_zero_left] at hcop; subst hcop
      have hsub : (Finset.Icc 1 N).filter (fun a => a % 0 = r₁ ∧ a % 1 = r₂) ⊆ {r₁} := fun a ha => by
        simp only [Finset.mem_filter, Nat.mod_zero] at ha; exact Finset.mem_singleton.mpr ha.2.1
      exact (Finset.card_le_card hsub).trans (by simp)
    · rcases Nat.eq_zero_or_pos m₂ with rfl | hm₂
      · simp only [Nat.coprime_zero_right] at hcop; subst hcop
        have hsub : (Finset.Icc 1 N).filter (fun a => a % 1 = r₁ ∧ a % 0 = r₂) ⊆ {r₂} := fun a ha => by
          simp only [Finset.mem_filter, Nat.mod_zero] at ha; exact Finset.mem_singleton.mpr ha.2.2
        exact (Finset.card_le_card hsub).trans (by simp)
      · exact card_Icc_mod_coprime_le hm₁ hm₂ hcop
  c7_lower := c7_lower
  crt_237_union_le := crt_237_union_le
  crt_23_union_le := crt_23_union_le
  sum_ge11 := sum_inv_sq_ge11_le
  sum_no25 := sum_inv_sq_no25_le
  sum_no35 := sum_inv_sq_no35_le
  sum_1m4_ge13 := sum_inv_sq_1mod4_ge13_le
  sum_1m4_ge29 := sum_inv_sq_1mod4_ge29_le
  sum_1m4_le400 := sum_inv_sq_1mod4_le400_le
  sum_1m4_37_400 := sum_inv_sq_1mod4_37_400_le
  sum_1m4_gt400 := fun P hP => sum_inv_sq_1mod4_tail_ge401 P (fun p hp => ⟨(hP p hp).2.1, (hP p hp).2.2⟩)
  pi4_400 := pi4_400_le
  pi4_37_400 := pi4_37_400_le
  large_mod25_cop := large_mod25_cop_impl
  large_mod25_even := large_mod25_even_impl
  large_mod25_div3 := large_mod25_div3_impl
  large_any_odd := large_any_odd_impl
  large_any_even := large_any_even_impl
  diag_prime_mod4_ge13 := diag_prime_mod4_ge13
  diag_two_roots := diag_two_roots_mod_psq
  diag_single_root := diag_single_root_of_gt_sqrt
  card_IsStar_mod4_psq_le := card_IsStar_mod4_psq_le_impl
  card_IsStar_psq_le := card_IsStar_psq_le_impl
  diag_large_120 := diag_large_120_impl

end OMA.P_Erdos848_R1_H2_R1_H1


theorem OMA.solution : OMA.R_Erdos848_erdos_848_R1_H2_R1.H1 :=
  OMA.P_Erdos848_R1_H2_R1_H1.assemble_H1_from_engine OMA.P_Erdos848_R1_H2_R1_H1.verifiedEngine

end Middle848

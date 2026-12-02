import MiddleNat848
import IntegerTheta848
import Mathlib.Tactic.Ring

namespace Middle848

open scoped BigOperators Finset Nat.Prime
namespace OMA.P_Erdos848_R1_H2_R1_H1
open Finset

lemma theta_32768_ge : (185835 : ℝ) * Real.log 2 ≤ 4 * Erdos848PrimeSum.θ 32768 := by
  have hsum : ∑ x ∈ Finset.Ico 0 32768, (statsStep x).2.2 = 185835 := by
    have h := (statsPow2_eq_sums 15 0).2.2
    rw [stats_p15_0] at h
    have h0 : (0 : ℕ) + 2 ^ 15 = 32768 := by norm_num
    rw [h0] at h; exact h.symm
  rw [Erdos848PrimeSum.theta_eq_sum_primesLE_log]
  have hsub : ((Finset.Ico 0 32768).filter (fun x => isPrimeCand32k x = true ∧ x ≤ 32760)) ⊆
      Nat.primesLE 32768 := by
    intro x hx
    have ⟨_, hc, hle⟩ := Finset.mem_filter.mp hx
    exact Nat.mem_primesLE.mpr ⟨by omega, isPrimeCand32k_imp_prime hle hc⟩
  have h1 : (185835 : ℕ) =
      ∑ x ∈ (Finset.Ico 0 32768).filter (fun x => isPrimeCand32k x = true ∧ x ≤ 32760),
        log2Quarter x := by
    rw [← hsum, ← Finset.sum_filter_add_sum_filter_not (Finset.Ico 0 32768)
      (fun x => isPrimeCand32k x = true ∧ x ≤ 32760)]
    have hzero : ∑ x ∈ (Finset.Ico 0 32768).filter
        (fun x => ¬ (isPrimeCand32k x = true ∧ x ≤ 32760)), (statsStep x).2.2 = 0 := by
      apply Finset.sum_eq_zero; intro x hx
      have hnot := (Finset.mem_filter.mp hx).2
      unfold statsStep
      by_cases hc : isPrimeCand32k x = true
      · have hgt : ¬ x ≤ 32760 := fun hle => hnot ⟨hc, hle⟩
        simp [hc, hgt]
      · simp [hc]
    rw [hzero, add_zero]
    apply Finset.sum_congr rfl; intro x hx
    have ⟨hc, hle⟩ := (Finset.mem_filter.mp hx).2
    simp [statsStep, hc, hle]
  calc (185835 : ℝ) * Real.log 2
      = ((∑ x ∈ (Finset.Ico 0 32768).filter (fun x => isPrimeCand32k x = true ∧ x ≤ 32760),
          log2Quarter x : ℕ) : ℝ) * Real.log 2 := by rw [← h1]; norm_num
    _ = ∑ x ∈ (Finset.Ico 0 32768).filter (fun x => isPrimeCand32k x = true ∧ x ≤ 32760),
          (log2Quarter x : ℝ) * Real.log 2 := by rw [Nat.cast_sum, Finset.sum_mul]
    _ ≤ ∑ x ∈ (Finset.Ico 0 32768).filter (fun x => isPrimeCand32k x = true ∧ x ≤ 32760),
          4 * Real.log (x : ℝ) := by
        apply Finset.sum_le_sum; intro x hx
        have hxpr := (Nat.mem_primesLE.mp (hsub hx)).2
        have hpow : (2 : ℕ) ^ log2Quarter x ≤ x ^ 4 := two_pow_log2Quarter_le hxpr.two_le
        have hpowR : (2 : ℝ) ^ log2Quarter x ≤ (x : ℝ) ^ 4 := by exact_mod_cast hpow
        have hlog := Real.log_le_log (by positivity) hpowR
        simpa [Real.log_pow] using hlog
    _ = 4 * ∑ x ∈ (Finset.Ico 0 32768).filter (fun x => isPrimeCand32k x = true ∧ x ≤ 32760),
          Real.log (x : ℝ) := (Finset.mul_sum ..).symm
    _ ≤ 4 * ∑ x ∈ Nat.primesLE 32768, Real.log (x : ℝ) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply Finset.sum_le_sum_of_subset_of_nonneg hsub
        intro x hx _; exact Real.log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp hx).2.one_lt.le)

lemma prime_count_32k_gt {X : ℕ} (hX : 32768 ≤ X) :
    60 * ((Nat.primesLE X).filter (fun p => 32768 < p)).card + 185835 ≤ 8 * X := by
  let L := (Nat.primesLE X).filter (fun p => 32768 < p)
  have hdisj : Disjoint (Nat.primesLE 32768) L := Finset.disjoint_left.mpr fun p hp1 hp2 => by
    have h1 := (Nat.mem_primesLE.mp hp1).1; have h2 := (Finset.mem_filter.mp hp2).2; omega
  have hunion : Nat.primesLE 32768 ∪ L ⊆ Nat.primesLE X := fun p hp => by
    rcases Finset.mem_union.mp hp with h1 | h2
    · exact Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp h1).1.trans hX, (Nat.mem_primesLE.mp h1).2⟩
    · exact (Finset.mem_filter.mp h2).1
  have hLtheta : (L.card : ℝ) * (15 * Real.log 2) + Erdos848PrimeSum.θ 32768 ≤
      Erdos848PrimeSum.θ X := by
    rw [Erdos848PrimeSum.theta_eq_sum_primesLE_log, Erdos848PrimeSum.theta_eq_sum_primesLE_log]
    have hLlog : (L.card : ℝ) * (15 * Real.log 2) ≤ ∑ p ∈ L, Real.log (p : ℝ) := by
      calc (L.card : ℝ) * (15 * Real.log 2) = ∑ _p ∈ L, (15 * Real.log 2) := by simp
        _ ≤ ∑ p ∈ L, Real.log (p : ℝ) := by
            apply Finset.sum_le_sum; intro p hp
            have hgt := (Finset.mem_filter.mp hp).2
            have hpow : ((2 : ℝ) ^ (15 : ℕ)) ≤ (p : ℝ) := by
              have : (2 : ℕ) ^ 15 = 32768 := by decide
              exact_mod_cast (show 2 ^ 15 ≤ p by omega)
            simpa [Real.log_pow] using Real.log_le_log (by positivity) hpow
    have hsum_union : (∑ p ∈ Nat.primesLE 32768, Real.log (p : ℝ)) + (∑ p ∈ L, Real.log (p : ℝ)) ≤
        ∑ p ∈ Nat.primesLE X, Real.log (p : ℝ) := by
      rw [← Finset.sum_union hdisj]
      apply Finset.sum_le_sum_of_subset_of_nonneg hunion
      intro p hp _; exact Real.log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt.le)
    linarith
  have hupper := Erdos848PrimeSum.theta_le_log4_mul X
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  rw [hlog4] at hupper
  have hth := theta_32768_ge
  have hLbound : (60 : ℝ) * (L.card : ℝ) + 185835 ≤ 8 * (X : ℝ) := by
    apply (mul_le_mul_iff_right₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mp
    linarith
  exact_mod_cast hLbound

lemma prime_count_32k {X : ℕ} (hX : 32768 ≤ X) :
    60 * (Nat.primesLE X).card ≤ 8 * X + 60 * 428 := by
  let L := (Nat.primesLE X).filter (fun p => 32768 < p)
  let S := (Nat.primesLE X).filter (fun p => ¬ 32768 < p)
  have hpart : L.card + S.card = (Nat.primesLE X).card := Finset.card_filter_add_card_filter_not _
  have hSsub : S ⊆ Nat.primesLE 32768 := fun p hp => by
    have ⟨hm, hle⟩ := Finset.mem_filter.mp hp
    exact Nat.mem_primesLE.mpr ⟨by omega, (Nat.mem_primesLE.mp hm).2⟩
  have hScard : S.card ≤ 3512 := (Finset.card_le_card hSsub).trans primesLE_32768_le
  have hL : 60 * L.card + 185835 ≤ 8 * X := prime_count_32k_gt hX
  omega

lemma prime_count_32k_mod4 {X : ℕ} (hX : 32768 ≤ X) :
    60 * ((Nat.primesLE X).filter (fun p => p % 4 = 1)).card + 60 * 1338 ≤ 8 * X := by
  have hsub : (Nat.primesLE X).filter (fun p => p % 4 = 1) ⊆
      ((Nat.primesLE 32768).filter (fun p => p % 4 = 1)) ∪
      ((Nat.primesLE X).filter (fun p => 32768 < p)) := fun p hp => by
    have ⟨hm, hm4⟩ := Finset.mem_filter.mp hp
    by_cases hgt : 32768 < p
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hm, hgt⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨Nat.mem_primesLE.mpr ⟨by omega, (Nat.mem_primesLE.mp hm).2⟩, hm4⟩)
  have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hS := primesLE_32768_mod4_le
  have hL := prime_count_32k_gt hX
  omega


end OMA.P_Erdos848_R1_H2_R1_H1
end Middle848

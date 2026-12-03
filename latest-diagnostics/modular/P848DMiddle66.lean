import P848DMiddle65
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
lemma not_four_dvd_of_even_or_same_odd {a b : ℕ}
    (h : b % 2 = 0 ∨ a % 2 = 0 ∨ (a % 4 = 1 ∧ b % 4 = 1) ∨ (a % 4 = 3 ∧ b % 4 = 3)) :
    ¬ 4 ∣ a * b + 1 := by
  intro h4
  have hm : (a * b + 1) % 4 = 0 := Nat.mod_eq_zero_of_dvd h4
  have hmul : (a * b) % 4 = ((a % 4) * (b % 4)) % 4 := Nat.mul_mod a b 4
  rcases h with hb0 | ha0 | ⟨ha1, hb1⟩ | ⟨ha3, hb3⟩
  · have : (a * b) % 2 = 0 := by
      rw [Nat.mul_mod, hb0, mul_zero]; rfl
    omega
  · have : (a * b) % 2 = 0 := by
      rw [Nat.mul_mod, ha0, zero_mul]; rfl
    omega
  · rw [ha1, hb1] at hmul; omega
  · rw [ha3, hb3] at hmul; omega

lemma not_25_dvd_of_isStar_7_18 {a b : ℕ}
    (ha : a % 25 = 7 ∨ a % 25 = 18) (hb : b % 25 ≠ 7 ∧ b % 25 ≠ 18) :
    ¬ 25 ∣ a * b + 1 := by
  intro h25
  have hm : (a * b + 1) % 25 = 0 := Nat.mod_eq_zero_of_dvd h25
  have h1 : ((a % 25) * (b % 25) + 1) % 25 = 0 := by
    have : (a * b) % 25 = ((a % 25) * (b % 25)) % 25 := Nat.mul_mod a b 25
    omega
  have hchk : ∀ y : Fin 25, (7 * y.val + 1) % 25 = 0 ∨ (18 * y.val + 1) % 25 = 0 →
      y.val = 7 ∨ y.val = 18 := by decide
  have hy : (7 * (b % 25) + 1) % 25 = 0 ∨ (18 * (b % 25) + 1) % 25 = 0 := by
    rcases ha with h7 | h18
    · left; rwa [h7] at h1
    · right; rwa [h18] at h1
  rcases hchk ⟨b % 25, Nat.mod_lt _ (by decide)⟩ hy with h7 | h18
  · exact hb.1 h7
  · exact hb.2 h18

lemma sum_Q_classes_le (E : VerifiedEngine) {N b M : ℕ} (hM : 0 < M) (hM100 : M ∣ 100)
    (rs : List ℕ) (hrs : 1 ≤ rs.length)
    (S : Finset ℕ) (hS_mod : ∀ a ∈ S, a ∈ Icc 1 N ∧ ∃ r ∈ rs, a % M = r)
    (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime ∧ p ≠ 2 ∧ p ≠ 5 ∧ ¬ p ∣ b)
    (pi_sq : ℕ) (hQsm : (Q.filter (fun p => p * p ≤ N)).card ≤ pi_sq) :
    ((∑ p ∈ Q, (S.filter (fun a => p * p ∣ a * b + 1)).card : ℕ) : ℝ) ≤
      ((rs.length : ℝ) / (M : ℝ)) * (N : ℝ) * (1632 / 10000 : ℝ) +
      ((rs.length - 1 : ℕ) : ℝ) * (pi_sq : ℝ) + (Q.card : ℝ) := by
  let Q_sm := Q.filter (fun p => p * p ≤ N)
  let Q_lg := Q.filter (fun p => ¬ p * p ≤ N)
  have hpart_sum : ∑ p ∈ Q, (S.filter (fun a => p * p ∣ a * b + 1)).card =
      (∑ p ∈ Q_sm, (S.filter (fun a => p * p ∣ a * b + 1)).card) +
      (∑ p ∈ Q_lg, (S.filter (fun a => p * p ∣ a * b + 1)).card) :=
    (Finset.sum_filter_add_sum_filter_not Q (fun p => p * p ≤ N) _).symm
  have hpart_card : Q_sm.card + Q_lg.card = Q.card := Finset.card_filter_add_card_filter_not _
  have hlg : ∑ p ∈ Q_lg, (S.filter (fun a => p * p ∣ a * b + 1)).card ≤ Q_lg.card := by
    calc ∑ p ∈ Q_lg, (S.filter (fun a => p * p ∣ a * b + 1)).card
        ≤ ∑ _p ∈ Q_lg, 1 := by
          apply Finset.sum_le_sum
          intro p hp
          have ⟨hpQ, hgt⟩ := Finset.mem_filter.mp hp
          have ⟨hpr, _, _, hnb⟩ := hQ p hpQ
          obtain ⟨c, _, hc⟩ := E.prime_sq_dvd_mul_add_one_iff hpr hnb
          have hsub : S.filter (fun a => p * p ∣ a * b + 1) ⊆
              (Finset.Icc 1 N).filter (fun a => a % (p * p) = c) := by
            intro a ha
            have ⟨haS, hpd⟩ := Finset.mem_filter.mp ha
            exact Finset.mem_filter.mpr ⟨(hS_mod a haS).1, (hc a).mp hpd⟩
          exact (Finset.card_le_card hsub).trans (E.card_Icc_mod_le_one (by omega))
      _ = Q_lg.card := by simp
  have hsm : ((∑ p ∈ Q_sm, (S.filter (fun a => p * p ∣ a * b + 1)).card : ℕ) : ℝ) ≤
      ((rs.length : ℝ) / (M : ℝ)) * (N : ℝ) * (1632 / 10000 : ℝ) + (rs.length : ℝ) * (Q_sm.card : ℝ) := by
    rw [Nat.cast_sum]
    have hterm : ∀ p ∈ Q_sm,
        ((S.filter (fun a => p * p ∣ a * b + 1)).card : ℝ) ≤
          ((rs.length : ℝ) / (M : ℝ)) * (N : ℝ) * ((1 : ℝ) / (p : ℝ) ^ 2) + (rs.length : ℝ) := by
      intro p hp
      have ⟨hpQ, _⟩ := Finset.mem_filter.mp hp
      have ⟨hpr, hne2, hne5, hnb⟩ := hQ p hpQ
      obtain ⟨c, _, hc⟩ := E.prime_sq_dvd_mul_add_one_iff hpr hnb
      have hcop100 : Nat.Coprime 100 (p * p) := by
        have h2 : Nat.Coprime 4 (p * p) := by
          rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_two]
          exact ((Nat.prime_two.coprime_iff_not_dvd.mpr (fun h => by
            rcases hpr.eq_one_or_self_of_dvd 2 h with h1 | h2 <;> omega)).pow_left 2).pow_right 2
        have h5 : Nat.Coprime 25 (p * p) := by
          rw [show (25 : ℕ) = 5 ^ 2 by decide, ← pow_two]
          exact ((Nat.prime_five.coprime_iff_not_dvd.mpr (fun h => by
            rcases hpr.eq_one_or_self_of_dvd 5 h with h1 | h2 <;> omega)).pow_left 2).pow_right 2
        exact (show (100 : ℕ) = 4 * 25 by decide) ▸ h2.mul_left h5
      have hcopM : Nat.Coprime M (p * p) := hcop100.coprime_dvd_left hM100
      have hsub : S.filter (fun a => p * p ∣ a * b + 1) ⊆
          rs.toFinset.biUnion (fun r => (Finset.Icc 1 N).filter (fun a => a % M = r ∧ a % (p * p) = c)) := by
        intro a ha
        have ⟨haS, hpd⟩ := Finset.mem_filter.mp ha
        obtain ⟨haI, r, hr, har⟩ := hS_mod a haS
        exact Finset.mem_biUnion.mpr ⟨r, List.mem_toFinset.mpr hr,
          Finset.mem_filter.mpr ⟨haI, har, (hc a).mp hpd⟩⟩
      have hcard_le : (S.filter (fun a => p * p ∣ a * b + 1)).card ≤ rs.length * (N / (M * (p * p)) + 1) :=
        calc (S.filter (fun a => p * p ∣ a * b + 1)).card
            ≤ (rs.toFinset.biUnion (fun r => (Finset.Icc 1 N).filter (fun a => a % M = r ∧ a % (p * p) = c))).card :=
              Finset.card_le_card hsub
          _ ≤ ∑ r ∈ rs.toFinset, ((Finset.Icc 1 N).filter (fun a => a % M = r ∧ a % (p * p) = c)).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ _r ∈ rs.toFinset, (N / (M * (p * p)) + 1) :=
              Finset.sum_le_sum fun _ _ => E.card_Icc_mod_coprime_le hcopM
          _ = rs.toFinset.card * (N / (M * (p * p)) + 1) := by simp
          _ ≤ rs.length * (N / (M * (p * p)) + 1) := Nat.mul_le_mul_right _ (List.toFinset_card_le rs)
      have hcardR : ((S.filter (fun a => p * p ∣ a * b + 1)).card : ℝ) ≤
          (rs.length : ℝ) * (((N / (M * (p * p)) : ℕ) : ℝ) + 1) := by exact_mod_cast hcard_le
      have hdiv := nat_div_le_real N (M * (p * p)) (Nat.mul_pos hM (Nat.mul_pos hpr.pos hpr.pos))
      have heq : (rs.length : ℝ) * ((N : ℝ) / ((M * (p * p) : ℕ) : ℝ)) =
          ((rs.length : ℝ) / (M : ℝ)) * (N : ℝ) * ((1 : ℝ) / (p : ℝ) ^ 2) := by
        push_cast; ring
      have hlen_nn : (0 : ℝ) ≤ (rs.length : ℝ) := by positivity
      nlinarith
    have hsum_no25 := E.sum_no25 Q_sm (fun p hp => by
      have ⟨hpr, h2, h5, _⟩ := hQ p (Finset.mem_filter.mp hp).1
      exact ⟨hpr, h2, h5⟩)
    calc ∑ p ∈ Q_sm, ((S.filter (fun a => p * p ∣ a * b + 1)).card : ℝ)
        ≤ ∑ p ∈ Q_sm, (((rs.length : ℝ) / (M : ℝ)) * (N : ℝ) * ((1 : ℝ) / (p : ℝ) ^ 2) + (rs.length : ℝ)) :=
          Finset.sum_le_sum hterm
      _ = ((rs.length : ℝ) / (M : ℝ)) * (N : ℝ) * (∑ p ∈ Q_sm, (1 : ℝ) / (p : ℝ) ^ 2) + (rs.length : ℝ) * (Q_sm.card : ℝ) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp [mul_comm]
      _ ≤ ((rs.length : ℝ) / (M : ℝ)) * (N : ℝ) * (1632 / 10000 : ℝ) + (rs.length : ℝ) * (Q_sm.card : ℝ) := by
          have hnn : (0 : ℝ) ≤ ((rs.length : ℝ) / (M : ℝ)) * (N : ℝ) := by positivity
          nlinarith
  have hpart_sumR : ((∑ p ∈ Q, (S.filter (fun a => p * p ∣ a * b + 1)).card : ℕ) : ℝ) =
      ((∑ p ∈ Q_sm, (S.filter (fun a => p * p ∣ a * b + 1)).card : ℕ) : ℝ) +
      ((∑ p ∈ Q_lg, (S.filter (fun a => p * p ∣ a * b + 1)).card : ℕ) : ℝ) := by exact_mod_cast hpart_sum
  have hlgR : ((∑ p ∈ Q_lg, (S.filter (fun a => p * p ∣ a * b + 1)).card : ℕ) : ℝ) ≤ (Q_lg.card : ℝ) := by
    exact_mod_cast hlg
  have hpart_cardR : (Q_sm.card : ℝ) + (Q_lg.card : ℝ) = (Q.card : ℝ) := by exact_mod_cast hpart_card
  have hQsmR : (Q_sm.card : ℝ) ≤ (pi_sq : ℝ) := by exact_mod_cast hQsm
  have hsub1 : ((rs.length - 1 : ℕ) : ℝ) = (rs.length : ℝ) - 1 := by rw [Nat.cast_sub hrs]; simp
  rw [hpart_sumR, hsub1]
  have hnn : (0 : ℝ) ≤ (rs.length : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (rs.length : ℝ) := by exact_mod_cast hrs
    linarith
  nlinarith

lemma primes_sq_le_card (E : VerifiedEngine) {N : ℕ} (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime) :
    (N ≤ 10000000 → (Q.filter (fun p => p * p ≤ N)).card ≤ 446) ∧
    (N ≤ 40000000 → (Q.filter (fun p => p * p ≤ N)).card ≤ 1028) ∧
    (N < 160000000 → (Q.filter (fun p => p * p ≤ N)).card ≤ 1900) := by
  refine ⟨fun h10 => ?_, fun h40 => ?_, fun h160 => ?_⟩
  · have hsub : Q.filter (fun p => p * p ≤ N) ⊆ Nat.primesLE 3162 := fun p hp => by
      have ⟨hpQ, hsq⟩ := Finset.mem_filter.mp hp
      exact Nat.mem_primesLE.mpr ⟨by nlinarith, hQ p hpQ⟩
    exact (Finset.card_le_card hsub).trans E.pi_3162
  · have hsub : Q.filter (fun p => p * p ≤ N) ⊆ Nat.primesLE 8192 := fun p hp => by
      have ⟨hpQ, hsq⟩ := Finset.mem_filter.mp hp
      exact Nat.mem_primesLE.mpr ⟨by nlinarith, hQ p hpQ⟩
    exact (Finset.card_le_card hsub).trans E.pi_8192
  · have hsub : Q.filter (fun p => p * p ≤ N) ⊆ Nat.primesLE 16384 := fun p hp => by
      have ⟨hpQ, hsq⟩ := Finset.mem_filter.mp hp
      exact Nat.mem_primesLE.mpr ⟨by nlinarith, hQ p hpQ⟩
    exact (Finset.card_le_card hsub).trans E.pi_16384

lemma primes4_2sq_le_card (E : VerifiedEngine) {N : ℕ} (Q : Finset ℕ)
    (hQ : ∀ p ∈ Q, p.Prime ∧ p % 4 = 1) :
    (N ≤ 10000000 → (Q.filter (fun p => p * p ≤ 2 * N)).card ≤ 509) ∧
    (N ≤ 40000000 → (Q.filter (fun p => p * p ≤ 2 * N)).card ≤ 941) ∧
    (N < 160000000 → (Q.filter (fun p => p * p ≤ 2 * N)).card ≤ 1746) := by
  refine ⟨fun h10 => ?_, fun h40 => ?_, fun h160 => ?_⟩
  · have hsub : Q.filter (fun p => p * p ≤ 2 * N) ⊆ (Nat.primesLE 8192).filter (fun p => p % 4 = 1) := fun p hp => by
      have ⟨hpQ, hsq⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨by nlinarith, (hQ p hpQ).1⟩, (hQ p hpQ).2⟩
    exact (Finset.card_le_card hsub).trans E.pi4_8192
  · have hsub : Q.filter (fun p => p * p ≤ 2 * N) ⊆ (Nat.primesLE 16384).filter (fun p => p % 4 = 1) := fun p hp => by
      have ⟨hpQ, hsq⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨by nlinarith, (hQ p hpQ).1⟩, (hQ p hpQ).2⟩
    exact (Finset.card_le_card hsub).trans E.pi4_16384
  · have hsub : Q.filter (fun p => p * p ≤ 2 * N) ⊆ (Nat.primesLE 32768).filter (fun p => p % 4 = 1) := fun p hp => by
      have ⟨hpQ, hsq⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨by nlinarith, (hQ p hpQ).1⟩, (hQ p hpQ).2⟩
    exact (Finset.card_le_card hsub).trans E.pi4_32768

lemma vCount_mod4_le (E : VerifiedEngine) {N r : ℕ} (hNlo : 5000000 < N) (hNhi : N < 160000000)
    (hr : r = 1 ∨ r = 3) :
    let S := (Finset.Icc 1 N).filter (fun a => ((a % 25 ≠ 7 ∧ a % 25 ≠ 18) ∧ a % 4 = r) ∧ ¬ Squarefree (a * a + 1))
    (N ≤ 10000000 → (S.card : ℝ) ≤ (23 / 100 * (273 / 10000) + 1 / 4 * (1 / 792) : ℝ) * (N : ℝ) +
      1746 + 8 * (((N : ℝ) / 120 - 32768) / 60 + 1) + 3744 + 360 + 509) ∧
    (N ≤ 40000000 → (S.card : ℝ) ≤ (23 / 100 * (273 / 10000) + 1 / 4 * (1 / 792) : ℝ) * (N : ℝ) +
      (2 / 15 : ℝ) * ((N : ℝ) / 120) - 1338 + 3744 + 360 + 941) ∧
    ((S.card : ℝ) ≤ (23 / 100 * (273 / 10000) + 1 / 4 * (1 / 792) : ℝ) * (N : ℝ) +
      (2 / 15 : ℝ) * ((N : ℝ) / 120) - 1338 + 3744 + 360 + 1746) := by
  intro S
  let Q := (Nat.primesLE (N / 120)).filter (fun p => p % 4 = 1 ∧ 13 ≤ p)
  let S_large := S.filter (fun a => ∀ q, q.Prime → 120 * q ≤ N → ¬ q * q ∣ a * a + 1)
  have hsub : S ⊆ (Q.biUnion (fun p => S.filter (fun a => p * p ∣ a * a + 1))) ∪ S_large := by
    intro a ha
    by_cases hsm : ∃ q, q.Prime ∧ 120 * q ≤ N ∧ q * q ∣ a * a + 1
    · obtain ⟨q, hq, h120q, hqd⟩ := hsm
      apply Finset.mem_union_left
      have ⟨hq4, hq13⟩ := E.diag_prime_mod4_ge13 (Finset.mem_filter.mp ha).2.1.1 hq hqd
      have hqle : q ≤ N / 120 := (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)
      exact Finset.mem_biUnion.mpr ⟨q, Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hqle, hq⟩, hq4, hq13⟩,
        Finset.mem_filter.mpr ⟨ha, hqd⟩⟩
    · push Not at hsm
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ha, hsm⟩)
  have hScard : S.card ≤ (∑ p ∈ Q, (S.filter (fun a => p * p ∣ a * a + 1)).card) + S_large.card :=
    calc S.card ≤ ((Q.biUnion (fun p => S.filter (fun a => p * p ∣ a * a + 1))) ∪ S_large).card := Finset.card_le_card hsub
      _ ≤ (Q.biUnion (fun p => S.filter (fun a => p * p ∣ a * a + 1))).card + S_large.card := Finset.card_union_le _ _
      _ ≤ (∑ p ∈ Q, (S.filter (fun a => p * p ∣ a * a + 1)).card) + S_large.card := Nat.add_le_add_right Finset.card_biUnion_le _
  have hSL : S_large.card ≤ 3744 := by
    apply E.diag_large_120 S_large hNlo
    intro a ha
    have ⟨haS, hno⟩ := Finset.mem_filter.mp ha
    have ⟨haI, ⟨hstar, _⟩, hnsq⟩ := Finset.mem_filter.mp haS
    obtain ⟨p, hp, hpd⟩ := E.exists_prime_sq_dvd hnsq
    have hbig : N < 120 * p := by by_contra hle; push Not at hle; exact hno p hp hle hpd
    exact ⟨haI, hstar, ⟨p, hp, hbig, hpd⟩, hno⟩
  
  let Q_le := Q.filter (fun p => p * p ≤ 2 * N)
  let Q_hi := Q.filter (fun p => ¬ p * p ≤ 2 * N)
  let Q_400 := Q_le.filter (fun p => p ≤ 400)
  let Q_mid := Q_le.filter (fun p => ¬ p ≤ 400)
  have hQ_sum : ∑ p ∈ Q, (S.filter (fun a => p * p ∣ a * a + 1)).card =
      (∑ p ∈ Q_400, (S.filter (fun a => p * p ∣ a * a + 1)).card) +
      (∑ p ∈ Q_mid, (S.filter (fun a => p * p ∣ a * a + 1)).card) +
      (∑ p ∈ Q_hi, (S.filter (fun a => p * p ∣ a * a + 1)).card) := by
    rw [← Finset.sum_filter_add_sum_filter_not Q (fun p => p * p ≤ 2 * N),
        ← Finset.sum_filter_add_sum_filter_not Q_le (fun p => p ≤ 400)]
  have hQ_card : Q_mid.card + Q_hi.card ≤ Q.card := by
    have h1 : Q_le.card + Q_hi.card = Q.card := Finset.card_filter_add_card_filter_not _
    have h2 : Q_mid.card ≤ Q_le.card := Finset.card_le_card (Finset.filter_subset _ _)
    omega
  have hQ400_card : Q_400.card ≤ 36 := by
    have hsub400 : Q_400 ⊆ (Nat.primesLE 400).filter (fun p => p % 4 = 1 ∧ 13 ≤ p) := fun p hp => by
      have ⟨hpLe, h400⟩ := Finset.mem_filter.mp hp
      have ⟨hpQ, _⟩ := Finset.mem_filter.mp hpLe
      have ⟨hm, h4, h13⟩ := Finset.mem_filter.mp hpQ
      exact Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨h400, (Nat.mem_primesLE.mp hm).2⟩, h4, h13⟩
    exact (Finset.card_le_card hsub400).trans E.pi4_400
  have hQ400_sum : ((∑ p ∈ Q_400, (S.filter (fun a => p * p ∣ a * a + 1)).card : ℕ) : ℝ) ≤
      (23 / 100 : ℝ) * (273 / 10000 : ℝ) * (N : ℝ) + 360 := by
    rw [Nat.cast_sum]
    have hterm : ∀ p ∈ Q_400, ((S.filter (fun a => p * p ∣ a * a + 1)).card : ℝ) ≤
        (23 / 100 : ℝ) * (N : ℝ) * ((2 : ℝ) / (p : ℝ) ^ 2) + 10 := by
      intro p hp
      have ⟨hpLe, _⟩ := Finset.mem_filter.mp hp
      have ⟨hm, h4, h13⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hpLe).1
      have hpr := (Nat.mem_primesLE.mp hm).2
      obtain ⟨r₁, r₂, hroots⟩ := E.diag_two_roots hpr (by omega)
      have hpp : 0 < p * p := Nat.mul_pos hpr.pos hpr.pos
      have hsub1 : S.filter (fun a => p * p ∣ a * a + 1) ⊆
          ((Finset.Icc 1 N).filter (fun a => (a % 25 ≠ 7 ∧ a % 25 ≠ 18) ∧ a % 4 = r ∧ a % (p * p) = r₁ % (p * p))) ∪
          ((Finset.Icc 1 N).filter (fun a => (a % 25 ≠ 7 ∧ a % 25 ≠ 18) ∧ a % 4 = r ∧ a % (p * p) = r₂ % (p * p))) := by
        intro a ha
        have ⟨haS, hpd⟩ := Finset.mem_filter.mp ha
        have ⟨haI, ⟨hstar, har⟩, _⟩ := Finset.mem_filter.mp haS
        rcases hroots a hpd with h1 | h2
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨haI, hstar, har, by rw [h1, Nat.mod_eq_of_lt (h1 ▸ Nat.mod_lt a hpp)]⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨haI, hstar, har, by rw [h2, Nat.mod_eq_of_lt (h2 ▸ Nat.mod_lt a hpp)]⟩)
      have hleU : (S.filter (fun a => p * p ∣ a * a + 1)).card ≤
          ((Finset.Icc 1 N).filter (fun a => (a % 25 ≠ 7 ∧ a % 25 ≠ 18) ∧ a % 4 = r ∧ a % (p * p) = r₁ % (p * p))).card +
          ((Finset.Icc 1 N).filter (fun a => (a % 25 ≠ 7 ∧ a % 25 ≠ 18) ∧ a % 4 = r ∧ a % (p * p) = r₂ % (p * p))).card :=
        (Finset.card_le_card hsub1).trans (Finset.card_union_le _ _)
      have hleR : ((S.filter (fun a => p * p ∣ a * a + 1)).card : ℝ) ≤
          (((Finset.Icc 1 N).filter (fun a => (a % 25 ≠ 7 ∧ a % 25 ≠ 18) ∧ a % 4 = r ∧ a % (p * p) = r₁ % (p * p))).card : ℝ) +
          (((Finset.Icc 1 N).filter (fun a => (a % 25 ≠ 7 ∧ a % 25 ≠ 18) ∧ a % 4 = r ∧ a % (p * p) = r₂ % (p * p))).card : ℝ) := by
        exact_mod_cast hleU
      have hr1 := E.card_IsStar_mod4_psq_le (N := N) (r := r) hpr h13 (by omega) (Nat.mod_lt r₁ hpp)
      have hr2 := E.card_IsStar_mod4_psq_le (N := N) (r := r) hpr h13 (by omega) (Nat.mod_lt r₂ hpp)
      linarith [show 2 * ((23 / 100 : ℝ) * (N : ℝ) / (p : ℝ) ^ 2) = (23 / 100 : ℝ) * (N : ℝ) * ((2 : ℝ) / (p : ℝ) ^ 2) by ring]
    have hsum400 := E.sum_1m4_le400 Q_400 (fun p hp => by
      have ⟨hpLe, h400⟩ := Finset.mem_filter.mp hp
      have ⟨hm, h4, h13⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hpLe).1
      exact ⟨(Nat.mem_primesLE.mp hm).2, h4, h13, h400⟩)
    have hQ400R : (Q_400.card : ℝ) ≤ 36 := by exact_mod_cast hQ400_card
    calc ∑ p ∈ Q_400, ((S.filter (fun a => p * p ∣ a * a + 1)).card : ℝ)
        ≤ ∑ p ∈ Q_400, ((23 / 100 : ℝ) * (N : ℝ) * ((2 : ℝ) / (p : ℝ) ^ 2) + 10) := Finset.sum_le_sum hterm
      _ = (23 / 100 : ℝ) * (N : ℝ) * (∑ p ∈ Q_400, (2 : ℝ) / (p : ℝ) ^ 2) + 10 * (Q_400.card : ℝ) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp [mul_comm]
      _ ≤ (23 / 100 : ℝ) * (273 / 10000 : ℝ) * (N : ℝ) + 360 := by
          have hnn : (0 : ℝ) ≤ (23 / 100 : ℝ) * (N : ℝ) := by positivity
          nlinarith
  have hQmid_sum : ((∑ p ∈ Q_mid, (S.filter (fun a => p * p ∣ a * a + 1)).card : ℕ) : ℝ) ≤
      (1 / 4 : ℝ) * (1 / 792 : ℝ) * (N : ℝ) + 2 * (Q_mid.card : ℝ) := by
    rw [Nat.cast_sum]
    have hterm : ∀ p ∈ Q_mid, ((S.filter (fun a => p * p ∣ a * a + 1)).card : ℝ) ≤
        (1 / 4 : ℝ) * (N : ℝ) * ((2 : ℝ) / (p : ℝ) ^ 2) + 2 := by
      intro p hp
      have ⟨hpLe, hgt⟩ := Finset.mem_filter.mp hp
      have ⟨hm, h4, h13⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hpLe).1
      have hpr := (Nat.mem_primesLE.mp hm).2
      obtain ⟨r₁, r₂, hroots⟩ := E.diag_two_roots hpr (by omega)
      have hcop4 : Nat.Coprime 4 (p * p) := by
        rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_two]
        exact ((Nat.prime_two.coprime_iff_not_dvd.mpr (fun h => by
          rcases hpr.eq_one_or_self_of_dvd 2 h with h1 | h2 <;> omega)).pow_left 2).pow_right 2
      have hsub1 : S.filter (fun a => p * p ∣ a * a + 1) ⊆
          ((Finset.Icc 1 N).filter (fun a => a % 4 = r ∧ a % (p * p) = r₁)) ∪
          ((Finset.Icc 1 N).filter (fun a => a % 4 = r ∧ a % (p * p) = r₂)) := by
        intro a ha
        have ⟨haS, hpd⟩ := Finset.mem_filter.mp ha
        have ⟨haI, ⟨_, har⟩, _⟩ := Finset.mem_filter.mp haS
        rcases hroots a hpd with h1 | h2
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨haI, har, h1⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨haI, har, h2⟩)
      have hleU : (S.filter (fun a => p * p ∣ a * a + 1)).card ≤ 2 * (N / (4 * (p * p)) + 1) := by
        have h1 := (Finset.card_le_card hsub1).trans (Finset.card_union_le _ _)
        have h2 := E.card_Icc_mod_coprime_le (N := N) (r₁ := r) (r₂ := r₁) hcop4
        have h3 := E.card_Icc_mod_coprime_le (N := N) (r₁ := r) (r₂ := r₂) hcop4
        omega
      have hleR : ((S.filter (fun a => p * p ∣ a * a + 1)).card : ℝ) ≤ 2 * (((N / (4 * (p * p)) : ℕ) : ℝ) + 1) := by
        exact_mod_cast hleU
      have hdiv := nat_div_le_real N (4 * (p * p)) (Nat.mul_pos (by decide) (Nat.mul_pos hpr.pos hpr.pos))
      have heq : 2 * ((N : ℝ) / ((4 * (p * p) : ℕ) : ℝ)) = (1 / 4 : ℝ) * (N : ℝ) * ((2 : ℝ) / (p : ℝ) ^ 2) := by
        push_cast; ring
      linarith
    have hsum_gt := E.sum_1m4_gt400 Q_mid (fun p hp => by
      have ⟨hpLe, hgt⟩ := Finset.mem_filter.mp hp
      have ⟨hm, h4, _⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hpLe).1
      exact ⟨(Nat.mem_primesLE.mp hm).2, h4, by omega⟩)
    calc ∑ p ∈ Q_mid, ((S.filter (fun a => p * p ∣ a * a + 1)).card : ℝ)
        ≤ ∑ p ∈ Q_mid, ((1 / 4 : ℝ) * (N : ℝ) * ((2 : ℝ) / (p : ℝ) ^ 2) + 2) := Finset.sum_le_sum hterm
      _ = (1 / 4 : ℝ) * (N : ℝ) * (∑ p ∈ Q_mid, (2 : ℝ) / (p : ℝ) ^ 2) + 2 * (Q_mid.card : ℝ) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp [mul_comm]
      _ ≤ (1 / 4 : ℝ) * (1 / 792 : ℝ) * (N : ℝ) + 2 * (Q_mid.card : ℝ) := by
          have hnn : (0 : ℝ) ≤ (1 / 4 : ℝ) * (N : ℝ) := by positivity
          nlinarith
  have hQhi_sum : ∑ p ∈ Q_hi, (S.filter (fun a => p * p ∣ a * a + 1)).card ≤ Q_hi.card := by
    calc ∑ p ∈ Q_hi, (S.filter (fun a => p * p ∣ a * a + 1)).card
        ≤ ∑ _p ∈ Q_hi, 1 := by
          apply Finset.sum_le_sum
          intro p hp
          have ⟨hpQ, hgt⟩ := Finset.mem_filter.mp hp
          have ⟨hm, _, h13⟩ := Finset.mem_filter.mp hpQ
          have hpr := (Nat.mem_primesLE.mp hm).2
          have hsub1 : S.filter (fun a => p * p ∣ a * a + 1) ⊆ (Finset.Icc 1 N).filter (fun a => p * p ∣ a * a + 1) :=
            fun a ha => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1, (Finset.mem_filter.mp ha).2⟩
          exact (Finset.card_le_card hsub1).trans (E.diag_single_root hpr (by omega) (by omega))
      _ = Q_hi.card := by simp
  have hQ_sub : Q ⊆ (Nat.primesLE (N / 120)).filter (fun p => p % 4 = 1) := fun p hp => by
    have ⟨hm, h4, _⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hm, h4⟩
  have hQ_le_pi4 : Q.card ≤ ((Nat.primesLE (N / 120)).filter (fun p => p % 4 = 1)).card := Finset.card_le_card hQ_sub
  have hpi4_cheb : (((Nat.primesLE (N / 120)).filter (fun p => p % 4 = 1)).card : ℝ) ≤
      (2 / 15 : ℝ) * ((N : ℝ) / 120) - 1338 := by
    have h1 := E.pi_32k_mod4 (X := N / 120) (by omega)
    have h1R : (60 : ℝ) * (((Nat.primesLE (N / 120)).filter (fun p => p % 4 = 1)).card : ℝ) + 60 * 1338 ≤
        8 * ((N / 120 : ℕ) : ℝ) := by exact_mod_cast h1
    have hdiv := nat_div_le_real N 120 (by decide)
    linarith
  have hpi4_wheel : (((Nat.primesLE (N / 120)).filter (fun p => p % 4 = 1)).card : ℝ) ≤
      1746 + 8 * (((N : ℝ) / 120 - 32768) / 60 + 1) := by
    have hsubW : (Nat.primesLE (N / 120)).filter (fun p => p % 4 = 1) ⊆
        ((Nat.primesLE 32768).filter (fun p => p % 4 = 1)) ∪
        ((Nat.primesLE (N / 120)).filter (fun p => 32768 < p ∧ p % 4 = 1)) := by
      intro p hp
      have ⟨hm, h4⟩ := Finset.mem_filter.mp hp
      by_cases hgt : 32768 < p
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hm, hgt, h4⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨by omega, (Nat.mem_primesLE.mp hm).2⟩, h4⟩)
    have hc1 := (Finset.card_le_card hsubW).trans (Finset.card_union_le _ _)
    have hc2 := E.pi4_32768
    have hc3 := E.pi4_wheel60 (X := N / 120) (by omega)
    have hcR : (((Nat.primesLE (N / 120)).filter (fun p => p % 4 = 1)).card : ℝ) ≤
        1746 + 8 * ((((N / 120 - 32768) / 60 : ℕ) : ℝ) + 1) := by
      have : ((Nat.primesLE (N / 120)).filter (fun p => p % 4 = 1)).card ≤
          1746 + 8 * ((N / 120 - 32768) / 60 + 1) := by omega
      exact_mod_cast this
    have hdiv1 := nat_div_le_real (N / 120 - 32768) 60 (by decide)
    have hdiv2 := nat_div_le_real N 120 (by decide)
    have hsub_cast : (((N / 120 - 32768 : ℕ) : ℝ)) = ((N / 120 : ℕ) : ℝ) - 32768 := by
      rw [Nat.cast_sub (by omega)]; norm_num
    rw [hsub_cast] at hdiv1
    linarith
  have hQmid_le_Qle : Q_mid.card ≤ (Q.filter (fun p => p * p ≤ 2 * N)).card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  have hQ4 := primes4_2sq_le_card E (N := N) Q (fun p hp => by
    have ⟨hm, h4, _⟩ := Finset.mem_filter.mp hp; exact ⟨(Nat.mem_primesLE.mp hm).2, h4⟩)
  have hScardR : (S.card : ℝ) ≤
      ((∑ p ∈ Q_400, (S.filter (fun a => p * p ∣ a * a + 1)).card : ℕ) : ℝ) +
      ((∑ p ∈ Q_mid, (S.filter (fun a => p * p ∣ a * a + 1)).card : ℕ) : ℝ) +
      ((∑ p ∈ Q_hi, (S.filter (fun a => p * p ∣ a * a + 1)).card : ℕ) : ℝ) +
      (S_large.card : ℝ) := by
    have : S.card ≤ (∑ p ∈ Q_400, (S.filter (fun a => p * p ∣ a * a + 1)).card) +
        (∑ p ∈ Q_mid, (S.filter (fun a => p * p ∣ a * a + 1)).card) +
        (∑ p ∈ Q_hi, (S.filter (fun a => p * p ∣ a * a + 1)).card) + S_large.card := by omega
    exact_mod_cast this
  have hQhiR : ((∑ p ∈ Q_hi, (S.filter (fun a => p * p ∣ a * a + 1)).card : ℕ) : ℝ) ≤ (Q_hi.card : ℝ) := by
    exact_mod_cast hQhi_sum
  have hSLR : (S_large.card : ℝ) ≤ 3744 := by exact_mod_cast hSL
  have hQcardR : (Q_mid.card : ℝ) + (Q_hi.card : ℝ) ≤ (((Nat.primesLE (N / 120)).filter (fun p => p % 4 = 1)).card : ℝ) := by
    exact_mod_cast hQ_card.trans hQ_le_pi4
  refine ⟨fun h10 => ?_, fun h40 => ?_, ?_⟩
  · have hm : (Q_mid.card : ℝ) ≤ 509 := by exact_mod_cast hQmid_le_Qle.trans (hQ4.1 h10)
    linarith
  · have hm : (Q_mid.card : ℝ) ≤ 941 := by exact_mod_cast hQmid_le_Qle.trans (hQ4.2.1 h40)
    linarith
  · have hm : (Q_mid.card : ℝ) ≤ 1746 := by exact_mod_cast hQmid_le_Qle.trans (hQ4.2.2 hNhi)
    linarith


end OMA.P_Erdos848_R1_H2_R1_H1

end Middle848

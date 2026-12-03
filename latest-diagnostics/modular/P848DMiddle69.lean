import P848DMiddle68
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
lemma caseII_bound (E : VerifiedEngine) {N b : ℕ}
    (hNlo : 5000000 < N) (hNhi : N < 160000000)
    (hb : b ∈ Icc 1 N) (hstar : b % 25 ≠ 7 ∧ b % 25 ≠ 18) (hbe : b % 2 = 0) :
    ((Icc 1 N).filter (fun a => (a % 25 = 7 ∨ a % 25 = 18) ∧ ¬ Squarefree (a * b + 1))).card +
    ((Icc 1 N).filter (fun a => (a % 25 ≠ 7 ∧ a % 25 ≠ 18) ∧ a % 2 = 0 ∧ ¬ Squarefree (a * b + 1) ∧ ¬ Squarefree (a * a + 1))).card ≤
    ((Icc 1 N).filter (fun a => a % 25 = 7)).card := by
  let S1 := (Icc 1 N).filter (fun a => (a % 25 = 7 ∨ a % 25 = 18) ∧ ¬ Squarefree (a * b + 1))
  let S2 := (Icc 1 N).filter (fun a => (a % 25 ≠ 7 ∧ a % 25 ≠ 18) ∧ a % 2 = 0 ∧ ¬ Squarefree (a * b + 1) ∧ ¬ Squarefree (a * a + 1))
  let S2' := (Icc 1 N).filter (fun a => ((a % 25 ≠ 7 ∧ a % 25 ≠ 18) ∧ a % 2 = 0) ∧ ¬ Squarefree (a * a + 1))
  have hS2_le : (S2.card : ℝ) ≤ (S2'.card : ℝ) := by
    exact_mod_cast Finset.card_le_card fun a ha => by
      have ⟨haI, hst, hae, _, hns⟩ := Finset.mem_filter.mp ha
      exact Finset.mem_filter.mpr ⟨haI, ⟨hst, hae⟩, hns⟩
  have hb_even : 2 ∣ b := Nat.dvd_of_mod_eq_zero hbe
  have hS1_ok : ∀ a ∈ S1, ∀ p, p.Prime → p * p ∣ a * b + 1 → p ≠ 2 ∧ p ≠ 5 := by
    intro a ha p hp hd
    have ⟨_, ha718, _⟩ := Finset.mem_filter.mp ha
    exact ⟨fun h2 => E.not_sq_dvd_of_dvd (h2 ▸ hp) hb_even (h2 ▸ hd),
           fun h5 => not_25_dvd_of_isStar_7_18 ha718 hstar (by subst h5; exact hd)⟩
  have hS1_mod : ∀ a ∈ S1, a ∈ Icc 1 N ∧ ∃ r0 ∈ ([7, 18] : List ℕ), a % 25 = r0 := by
    intro a ha
    have ⟨haI, ha718, _⟩ := Finset.mem_filter.mp ha
    refine ⟨haI, ?_⟩
    rcases ha718 with h7 | h18
    · exact ⟨7, by simp, h7⟩
    · exact ⟨18, by simp, h18⟩
  apply c7_lower_real E hNlo
  suffices hsumR : (S1.card : ℝ) + (S2'.card : ℝ) ≤ (N : ℝ) / 25 - 2 by
    push_cast; linarith
  have hK_bound : ∀ K : ℕ, (K = 40 ∧ N ≤ 40000000 ∨ K = 48 ∧ 40000000 < N) →
      (S1.card : ℝ) + (S2'.card : ℝ) ≤ (N : ℝ) / 25 - 2 := by
    intro K hKspec
    have hKpos : 0 < K := by rcases hKspec with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
    have h32 : 32768 ≤ N / K := by rcases hKspec with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
    have hpi := pi_NK_real E hKpos h32
    have hsp1 := split_by_small_primes E (K := K) hKpos S1
      (fun a ha => ⟨(Finset.mem_filter.mp ha).1, (Finset.mem_filter.mp ha).2.2⟩)
      (fun p => p ≠ 2 ∧ p ≠ 5) hS1_ok
    let Q1 := (Nat.primesLE (N / K)).filter (fun p => ¬ p ∣ b ∧ p ≠ 2 ∧ p ≠ 5)
    let S1_lg := S1.filter (fun a => ∀ q, q.Prime → K * q ≤ N → ¬ q * q ∣ a * b + 1)
    have hQ1_card : (Q1.card : ℝ) ≤ ((Nat.primesLE (N / K)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
    have hQ1_sq := primes_sq_le_card E (N := N) Q1 (fun p hp => (Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1).2)
    have hSL1 := E.large_any_even (K := K) S1_lg hNlo hNhi hb hb_even hsp1.2
    have hS1R : (S1.card : ℝ) ≤ ((∑ p ∈ Q1, (S1.filter (fun a => p * p ∣ a * b + 1)).card : ℕ) : ℝ) + (S1_lg.card : ℝ) := by
      exact_mod_cast hsp1.1
    have hVev := vCount_even_le E hNlo hNhi
    rcases hKspec with ⟨rfl, hN40⟩ | ⟨rfl, hN40⟩
    · by_cases hN10 : N ≤ 10000000
      · have hQ1_s := sum_Q_classes_le E (M := 25) (by decide) (by decide) [7, 18] (by simp) S1 hS1_mod
          Q1 (fun p hp => by have ⟨hm, hnb, h2, h5⟩ := Finset.mem_filter.mp hp; exact ⟨(Nat.mem_primesLE.mp hm).2, h2, h5, hnb⟩)
          446 (hQ1_sq.1 hN10)
        simp only [List.length_cons, List.length_nil] at hQ1_s
        have hR1 : (S1_lg.card : ℝ) ≤ 12416 := by exact_mod_cast hSL1.1 hN10 rfl
        have hS2R := hVev.1 hN10
        have hNloR : (5000000 : ℝ) < N := by exact_mod_cast hNlo
        norm_num [-Nat.cast_sum] at hQ1_s ⊢; linarith
      · have hQ1_s := sum_Q_classes_le E (M := 25) (by decide) (by decide) [7, 18] (by simp) S1 hS1_mod
          Q1 (fun p hp => by have ⟨hm, hnb, h2, h5⟩ := Finset.mem_filter.mp hp; exact ⟨(Nat.mem_primesLE.mp hm).2, h2, h5, hnb⟩)
          1028 (hQ1_sq.2.1 hN40)
        simp only [List.length_cons, List.length_nil] at hQ1_s
        have hR1 : (S1_lg.card : ℝ) ≤ 24320 := by exact_mod_cast hSL1.2.1 hN40 rfl
        have hS2R := hVev.2.1 hN40
        have hN10R : (10000000 : ℝ) < N := by exact_mod_cast (show 10000000 < N by omega)
        norm_num [-Nat.cast_sum] at hQ1_s ⊢; linarith
    · have hQ1_s := sum_Q_classes_le E (M := 25) (by decide) (by decide) [7, 18] (by simp) S1 hS1_mod
        Q1 (fun p hp => by have ⟨hm, hnb, h2, h5⟩ := Finset.mem_filter.mp hp; exact ⟨(Nat.mem_primesLE.mp hm).2, h2, h5, hnb⟩)
        1900 (hQ1_sq.2.2 hNhi)
      simp only [List.length_cons, List.length_nil] at hQ1_s
      have hR1 : (S1_lg.card : ℝ) ≤ 66496 := by exact_mod_cast hSL1.2.2 rfl
      have hS2R := hVev.2.2
      have hN40R : (40000000 : ℝ) < N := by exact_mod_cast hN40
      norm_num [-Nat.cast_sum] at hQ1_s ⊢; linarith
  by_cases hN40 : N ≤ 40000000
  · exact hK_bound 40 (Or.inl ⟨rfl, hN40⟩)
  · exact hK_bound 48 (Or.inr ⟨rfl, by omega⟩)

lemma vCount_ge37_le (E : VerifiedEngine) {N : ℕ} (hNlo : 5000000 < N) (hNhi : N < 160000000) :
    let S := (Finset.Icc 1 N).filter (fun a => (a % 25 ≠ 7 ∧ a % 25 ≠ 18) ∧
      ¬ 169 ∣ a * a + 1 ∧ ¬ 289 ∣ a * a + 1 ∧ ¬ 841 ∣ a * a + 1 ∧ ¬ Squarefree (a * a + 1))
    (N ≤ 10000000 → (S.card : ℝ) ≤ (23 / 25 * (62 / 10000) + 1 / 792 : ℝ) * (N : ℝ) +
      1746 + 8 * (((N : ℝ) / 120 - 32768) / 60 + 1) + 3744 + 330 + 509) ∧
    (N ≤ 40000000 → (S.card : ℝ) ≤ (23 / 25 * (62 / 10000) + 1 / 792 : ℝ) * (N : ℝ) +
      (2 / 15 : ℝ) * ((N : ℝ) / 120) - 1338 + 3744 + 330 + 941) ∧
    ((S.card : ℝ) ≤ (23 / 25 * (62 / 10000) + 1 / 792 : ℝ) * (N : ℝ) +
      (2 / 15 : ℝ) * ((N : ℝ) / 120) - 1338 + 3744 + 330 + 1746) := by
  intro S
  let Q := (Nat.primesLE (N / 120)).filter (fun p => p % 4 = 1 ∧ 37 ≤ p)
  let S_large := S.filter (fun a => ∀ q, q.Prime → 120 * q ≤ N → ¬ q * q ∣ a * a + 1)
  have hsub : S ⊆ (Q.biUnion (fun p => S.filter (fun a => p * p ∣ a * a + 1))) ∪ S_large := by
    intro a ha
    by_cases hsm : ∃ q, q.Prime ∧ 120 * q ≤ N ∧ q * q ∣ a * a + 1
    · obtain ⟨q, hq, h120q, hqd⟩ := hsm
      apply Finset.mem_union_left
      have ⟨_, hstar, h13n, h17n, h29n, _⟩ := Finset.mem_filter.mp ha
      have ⟨hq4, hq13⟩ := E.diag_prime_mod4_ge13 hstar hq hqd
      have hq37 : 37 ≤ q := by
        by_contra hlt; push Not at hlt
        have : q ≤ 36 := by omega
        interval_cases q <;> first
          | omega
          | exact absurd hq (by decide)
      have hqle : q ≤ N / 120 := (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)
      exact Finset.mem_biUnion.mpr ⟨q, Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hqle, hq⟩, hq4, hq37⟩,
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
    have ⟨haI, hstar, _, _, _, hnsq⟩ := Finset.mem_filter.mp haS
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
  have hQ400_card : Q_400.card ≤ 33 := by
    have hsub400 : Q_400 ⊆ (Nat.primesLE 400).filter (fun p => p % 4 = 1 ∧ 37 ≤ p) := fun p hp => by
      have ⟨hpLe, h400⟩ := Finset.mem_filter.mp hp
      have ⟨hm, h4, h37⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hpLe).1
      exact Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨h400, (Nat.mem_primesLE.mp hm).2⟩, h4, h37⟩
    exact (Finset.card_le_card hsub400).trans E.pi4_37_400
  have hQ400_sum : ((∑ p ∈ Q_400, (S.filter (fun a => p * p ∣ a * a + 1)).card : ℕ) : ℝ) ≤
      (23 / 25 : ℝ) * (62 / 10000 : ℝ) * (N : ℝ) + 330 := by
    rw [Nat.cast_sum]
    have hterm : ∀ p ∈ Q_400, ((S.filter (fun a => p * p ∣ a * a + 1)).card : ℝ) ≤
        (23 / 25 : ℝ) * (N : ℝ) * ((2 : ℝ) / (p : ℝ) ^ 2) + 10 := by
      intro p hp
      have ⟨hpLe, _⟩ := Finset.mem_filter.mp hp
      have ⟨hm, _, h37⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hpLe).1
      have hpr := (Nat.mem_primesLE.mp hm).2
      obtain ⟨r₁, r₂, hroots⟩ := E.diag_two_roots hpr (by omega)
      have hpp : 0 < p * p := Nat.mul_pos hpr.pos hpr.pos
      have hsub1 : S.filter (fun a => p * p ∣ a * a + 1) ⊆
          ((Finset.Icc 1 N).filter (fun a => (a % 25 ≠ 7 ∧ a % 25 ≠ 18) ∧ a % (p * p) = r₁ % (p * p))) ∪
          ((Finset.Icc 1 N).filter (fun a => (a % 25 ≠ 7 ∧ a % 25 ≠ 18) ∧ a % (p * p) = r₂ % (p * p))) := by
        intro a ha
        have ⟨haS, hpd⟩ := Finset.mem_filter.mp ha
        have ⟨haI, hstar, _⟩ := Finset.mem_filter.mp haS
        rcases hroots a hpd with h1 | h2
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨haI, hstar, by rw [h1, Nat.mod_eq_of_lt (h1 ▸ Nat.mod_lt a hpp)]⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨haI, hstar, by rw [h2, Nat.mod_eq_of_lt (h2 ▸ Nat.mod_lt a hpp)]⟩)
      have hleU := (Finset.card_le_card hsub1).trans (Finset.card_union_le _ _)
      have hleR : ((S.filter (fun a => p * p ∣ a * a + 1)).card : ℝ) ≤
          (((Finset.Icc 1 N).filter (fun a => (a % 25 ≠ 7 ∧ a % 25 ≠ 18) ∧ a % (p * p) = r₁ % (p * p))).card : ℝ) +
          (((Finset.Icc 1 N).filter (fun a => (a % 25 ≠ 7 ∧ a % 25 ≠ 18) ∧ a % (p * p) = r₂ % (p * p))).card : ℝ) := by
        exact_mod_cast hleU
      have hr1 := E.card_IsStar_psq_le (N := N) hpr (by omega) (Nat.mod_lt r₁ hpp)
      have hr2 := E.card_IsStar_psq_le (N := N) hpr (by omega) (Nat.mod_lt r₂ hpp)
      linarith [show 2 * ((23 / 25 : ℝ) * (N : ℝ) / (p : ℝ) ^ 2) = (23 / 25 : ℝ) * (N : ℝ) * ((2 : ℝ) / (p : ℝ) ^ 2) by ring]
    have hsum400 := E.sum_1m4_37_400 Q_400 (fun p hp => by
      have ⟨hpLe, h400⟩ := Finset.mem_filter.mp hp
      have ⟨hm, h4, h37⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hpLe).1
      exact ⟨(Nat.mem_primesLE.mp hm).2, h4, h37, h400⟩)
    have hQ400R : (Q_400.card : ℝ) ≤ 33 := by exact_mod_cast hQ400_card
    calc ∑ p ∈ Q_400, ((S.filter (fun a => p * p ∣ a * a + 1)).card : ℝ)
        ≤ ∑ p ∈ Q_400, ((23 / 25 : ℝ) * (N : ℝ) * ((2 : ℝ) / (p : ℝ) ^ 2) + 10) := Finset.sum_le_sum hterm
      _ = (23 / 25 : ℝ) * (N : ℝ) * (∑ p ∈ Q_400, (2 : ℝ) / (p : ℝ) ^ 2) + 10 * (Q_400.card : ℝ) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp [mul_comm]
      _ ≤ (23 / 25 : ℝ) * (62 / 10000 : ℝ) * (N : ℝ) + 330 := by
          have hnn : (0 : ℝ) ≤ (23 / 25 : ℝ) * (N : ℝ) := by positivity
          nlinarith
  have hQmid_sum : ((∑ p ∈ Q_mid, (S.filter (fun a => p * p ∣ a * a + 1)).card : ℕ) : ℝ) ≤
      (1 / 792 : ℝ) * (N : ℝ) + 2 * (Q_mid.card : ℝ) := by
    rw [Nat.cast_sum]
    have hterm : ∀ p ∈ Q_mid, ((S.filter (fun a => p * p ∣ a * a + 1)).card : ℝ) ≤
        (N : ℝ) * ((2 : ℝ) / (p : ℝ) ^ 2) + 2 := by
      intro p hp
      have ⟨hpLe, _⟩ := Finset.mem_filter.mp hp
      have ⟨hm, _, h37⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hpLe).1
      have hpr := (Nat.mem_primesLE.mp hm).2
      obtain ⟨r₁, r₂, hroots⟩ := E.diag_two_roots hpr (by omega)
      have hsub1 : S.filter (fun a => p * p ∣ a * a + 1) ⊆
          ((Finset.Icc 1 N).filter (fun a => a % (p * p) = r₁)) ∪
          ((Finset.Icc 1 N).filter (fun a => a % (p * p) = r₂)) := by
        intro a ha
        have ⟨haS, hpd⟩ := Finset.mem_filter.mp ha
        have haI := (Finset.mem_filter.mp haS).1
        rcases hroots a hpd with h1 | h2
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨haI, h1⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨haI, h2⟩)
      have hleU : (S.filter (fun a => p * p ∣ a * a + 1)).card ≤ 2 * (N / (p * p) + 1) := by
        have h1 := (Finset.card_le_card hsub1).trans (Finset.card_union_le _ _)
        have h2 := E.card_Icc_mod_le N (p * p) r₁
        have h3 := E.card_Icc_mod_le N (p * p) r₂
        omega
      have hleR : ((S.filter (fun a => p * p ∣ a * a + 1)).card : ℝ) ≤ 2 * (((N / (p * p) : ℕ) : ℝ) + 1) := by
        exact_mod_cast hleU
      have hdiv := nat_div_le_real N (p * p) (Nat.mul_pos hpr.pos hpr.pos)
      have heq : 2 * ((N : ℝ) / ((p * p : ℕ) : ℝ)) = (N : ℝ) * ((2 : ℝ) / (p : ℝ) ^ 2) := by
        push_cast; ring
      linarith
    have hsum_gt := E.sum_1m4_gt400 Q_mid (fun p hp => by
      have ⟨hpLe, hgt⟩ := Finset.mem_filter.mp hp
      have ⟨hm, h4, _⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hpLe).1
      exact ⟨(Nat.mem_primesLE.mp hm).2, h4, by omega⟩)
    calc ∑ p ∈ Q_mid, ((S.filter (fun a => p * p ∣ a * a + 1)).card : ℝ)
        ≤ ∑ p ∈ Q_mid, ((N : ℝ) * ((2 : ℝ) / (p : ℝ) ^ 2) + 2) := Finset.sum_le_sum hterm
      _ = (N : ℝ) * (∑ p ∈ Q_mid, (2 : ℝ) / (p : ℝ) ^ 2) + 2 * (Q_mid.card : ℝ) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp [mul_comm]
      _ ≤ (1 / 792 : ℝ) * (N : ℝ) + 2 * (Q_mid.card : ℝ) := by
          have hnn : (0 : ℝ) ≤ (N : ℝ) := by positivity
          nlinarith
  have hQhi_sum : ∑ p ∈ Q_hi, (S.filter (fun a => p * p ∣ a * a + 1)).card ≤ Q_hi.card := by
    calc ∑ p ∈ Q_hi, (S.filter (fun a => p * p ∣ a * a + 1)).card
        ≤ ∑ _p ∈ Q_hi, 1 := by
          apply Finset.sum_le_sum
          intro p hp
          have ⟨hpQ, hgt⟩ := Finset.mem_filter.mp hp
          have ⟨hm, _, h37⟩ := Finset.mem_filter.mp hpQ
          have hpr := (Nat.mem_primesLE.mp hm).2
          have hsub1 : S.filter (fun a => p * p ∣ a * a + 1) ⊆ (Finset.Icc 1 N).filter (fun a => p * p ∣ a * a + 1) :=
            fun a ha => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1, (Finset.mem_filter.mp ha).2⟩
          exact (Finset.card_le_card hsub1).trans (E.diag_single_root hpr (by omega) (by omega))
      _ = Q_hi.card := by simp
  have hQ_le_pi4 : Q.card ≤ ((Nat.primesLE (N / 120)).filter (fun p => p % 4 = 1)).card :=
    Finset.card_le_card fun p hp => by have ⟨hm, h4, _⟩ := Finset.mem_filter.mp hp; exact Finset.mem_filter.mpr ⟨hm, h4⟩
  have hpi4_cheb : (((Nat.primesLE (N / 120)).filter (fun p => p % 4 = 1)).card : ℝ) ≤
      (2 / 15 : ℝ) * ((N : ℝ) / 120) - 1338 := by
    have h1 := E.pi_32k_mod4 (X := N / 120) (by omega)
    have h1R : (60 : ℝ) * (((Nat.primesLE (N / 120)).filter (fun p => p % 4 = 1)).card : ℝ) + 60 * 1338 ≤
        8 * ((N / 120 : ℕ) : ℝ) := by exact_mod_cast h1
    linarith [nat_div_le_real N 120 (by decide)]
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

lemma caseII_prime_split_le (E : VerifiedEngine) {N b p pi_sq : ℕ}
    (hNlo : 5000000 < N) (hp : p.Prime) (hp13 : 13 ≤ p) (hp29 : p ≤ 29) (hpi_sq : pi_sq ≤ 1900)
    (Sp : Finset ℕ) (hSp : ∀ a ∈ Sp, a ∈ Icc 1 N ∧ (a % 25 ≠ 7 ∧ a % 25 ≠ 18) ∧ p * p ∣ a * a + 1)
    (Q_sm : Finset ℕ) (hQsm : ∀ q ∈ Q_sm, q.Prime ∧ q ≠ 2 ∧ q ≠ 5 ∧ ¬ q ∣ b) (hQsm_card : Q_sm.card ≤ pi_sq) :
    let Sp_hit := Sp.filter (fun a => p * p ∣ a * b + 1)
    let Sp_miss := Sp.filter (fun a => ¬ p * p ∣ a * b + 1)
    (Sp_hit.card : ℝ) + ((Sp_miss.filter (fun a => 25 ∣ a * b + 1)).card : ℝ) +
    ((∑ q ∈ Q_sm, (Sp_miss.filter (fun a => q * q ∣ a * b + 1)).card : ℕ) : ℝ) ≤
      (23 / 25 + 1 / 25 + 1632 / 10000 : ℝ) * ((N : ℝ) / (p : ℝ) ^ 2) + (pi_sq : ℝ) + 6 := by
  intro Sp_hit Sp_miss
  obtain ⟨r₁, r₂, hroots⟩ := E.diag_two_roots hp (by omega)
  have hpp : 0 < p * p := Nat.mul_pos hp.pos hp.pos
  
  have h_one_root : ∀ (r : ℕ),
      let Sr := Sp_miss.filter (fun a => a % (p * p) = r)
      ((Sr.filter (fun a => 25 ∣ a * b + 1)).card : ℝ) +
      ((∑ q ∈ Q_sm, (Sr.filter (fun a => q * q ∣ a * b + 1)).card : ℕ) : ℝ) ≤
        (1 / 25 + 1632 / 10000 : ℝ) * ((N : ℝ) / (p : ℝ) ^ 2) + (Q_sm.card : ℝ) + 1 := by
    intro r Sr
    have h5_le : ((Sr.filter (fun a => 25 ∣ a * b + 1)).card : ℝ) ≤ (1 / 25 : ℝ) * ((N : ℝ) / (p : ℝ) ^ 2) + 1 := by
      by_cases h5b : 5 ∣ b
      · have hemp : Sr.filter (fun a => 25 ∣ a * b + 1) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro a _ h25; exact E.not_sq_dvd_of_dvd Nat.prime_five h5b h25
        rw [hemp]; simp; positivity
      · obtain ⟨c5, _, hc5⟩ := E.prime_sq_dvd_mul_add_one_iff Nat.prime_five h5b
        have hcop5 : Nat.Coprime (p * p) 25 := by
          rw [← pow_two, show (25 : ℕ) = 5 ^ 2 by decide]
          exact ((hp.coprime_iff_not_dvd.mpr (fun h => by
            rcases Nat.prime_five.eq_one_or_self_of_dvd p h with h1 | h5 <;> omega)).pow_left 2).pow_right 2
        have hsub5 : Sr.filter (fun a => 25 ∣ a * b + 1) ⊆
            (Icc 1 N).filter (fun a => a % (p * p) = r ∧ a % 25 = c5) := fun a ha => by
          have ⟨haSr, h25⟩ := Finset.mem_filter.mp ha
          have ⟨haM, har⟩ := Finset.mem_filter.mp haSr
          exact Finset.mem_filter.mpr ⟨(hSp a (Finset.mem_filter.mp haM).1).1, har, (hc5 a).mp h25⟩
        have hc := (Finset.card_le_card hsub5).trans (E.card_Icc_mod_coprime_le hcop5)
        have hcR : ((Sr.filter (fun a => 25 ∣ a * b + 1)).card : ℝ) ≤ ((N / (p * p * 25) : ℕ) : ℝ) + 1 := by
          exact_mod_cast hc
        have hdiv := nat_div_le_real N (p * p * 25) (Nat.mul_pos hpp (by decide))
        have heq : (N : ℝ) / ((p * p * 25 : ℕ) : ℝ) = (1 / 25 : ℝ) * ((N : ℝ) / (p : ℝ) ^ 2) := by push_cast; ring
        linarith
    have hQ_le : ((∑ q ∈ Q_sm, (Sr.filter (fun a => q * q ∣ a * b + 1)).card : ℕ) : ℝ) ≤
        (1632 / 10000 : ℝ) * ((N : ℝ) / (p : ℝ) ^ 2) + (Q_sm.card : ℝ) := by
      rw [Nat.cast_sum]
      have hterm : ∀ q ∈ Q_sm, ((Sr.filter (fun a => q * q ∣ a * b + 1)).card : ℝ) ≤
          ((N : ℝ) / (p : ℝ) ^ 2) * ((1 : ℝ) / (q : ℝ) ^ 2) + 1 := by
        intro q hq
        have ⟨hqpr, _, _, hqnb⟩ := hQsm q hq
        by_cases hqp : q = p
        · have hemp : Sr.filter (fun a => q * q ∣ a * b + 1) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro a ha hqd
            have haM := (Finset.mem_filter.mp ha).1
            exact (Finset.mem_filter.mp haM).2 (hqp ▸ hqd)
          rw [hemp]; simp; positivity
        · obtain ⟨cq, _, hcq⟩ := E.prime_sq_dvd_mul_add_one_iff hqpr hqnb
          have hcopq : Nat.Coprime (p * p) (q * q) := by
            rw [← pow_two, ← pow_two]
            exact ((hp.coprime_iff_not_dvd.mpr (fun h => by
              rcases hqpr.eq_one_or_self_of_dvd p h with h1 | heq <;> omega)).pow_left 2).pow_right 2
          have hsubq : Sr.filter (fun a => q * q ∣ a * b + 1) ⊆
              (Icc 1 N).filter (fun a => a % (p * p) = r ∧ a % (q * q) = cq) := fun a ha => by
            have ⟨haSr, hqd⟩ := Finset.mem_filter.mp ha
            have ⟨haM, har⟩ := Finset.mem_filter.mp haSr
            exact Finset.mem_filter.mpr ⟨(hSp a (Finset.mem_filter.mp haM).1).1, har, (hcq a).mp hqd⟩
          have hc := (Finset.card_le_card hsubq).trans (E.card_Icc_mod_coprime_le hcopq)
          have hcR : ((Sr.filter (fun a => q * q ∣ a * b + 1)).card : ℝ) ≤ ((N / (p * p * (q * q)) : ℕ) : ℝ) + 1 := by
            exact_mod_cast hc
          have hdiv := nat_div_le_real N (p * p * (q * q)) (Nat.mul_pos hpp (Nat.mul_pos hqpr.pos hqpr.pos))
          have heq : (N : ℝ) / ((p * p * (q * q) : ℕ) : ℝ) = ((N : ℝ) / (p : ℝ) ^ 2) * ((1 : ℝ) / (q : ℝ) ^ 2) := by
            push_cast; ring
          linarith
      have hsum_no25 := E.sum_no25 Q_sm (fun q hq => by
        have ⟨hpr, h2, h5, _⟩ := hQsm q hq; exact ⟨hpr, h2, h5⟩)
      calc ∑ q ∈ Q_sm, ((Sr.filter (fun a => q * q ∣ a * b + 1)).card : ℝ)
          ≤ ∑ q ∈ Q_sm, (((N : ℝ) / (p : ℝ) ^ 2) * ((1 : ℝ) / (q : ℝ) ^ 2) + 1) := Finset.sum_le_sum hterm
        _ = ((N : ℝ) / (p : ℝ) ^ 2) * (∑ q ∈ Q_sm, (1 : ℝ) / (q : ℝ) ^ 2) + (Q_sm.card : ℝ) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp
        _ ≤ (1632 / 10000 : ℝ) * ((N : ℝ) / (p : ℝ) ^ 2) + (Q_sm.card : ℝ) := by
            have hnn : (0 : ℝ) ≤ (N : ℝ) / (p : ℝ) ^ 2 := by positivity
            nlinarith
    linarith
  have hQsmR : (Q_sm.card : ℝ) ≤ (pi_sq : ℝ) := by exact_mod_cast hQsm_card
  by_cases hhit_ne : Sp_hit.Nonempty
  · obtain ⟨a0, ha0⟩ := hhit_ne
    have ⟨ha0Sp, ha0b⟩ := Finset.mem_filter.mp ha0
    have hpb : ¬ p ∣ b := fun h => E.not_sq_dvd_of_dvd hp h ha0b
    obtain ⟨cp, hcp, hcp_iff⟩ := E.prime_sq_dvd_mul_add_one_iff hp hpb
    have hhit_le : (Sp_hit.card : ℝ) ≤ (23 / 25 : ℝ) * ((N : ℝ) / (p : ℝ) ^ 2) + 5 := by
      have hsub : Sp_hit ⊆ (Icc 1 N).filter (fun a => (a % 25 ≠ 7 ∧ a % 25 ≠ 18) ∧ a % (p * p) = cp) := fun a ha => by
        have ⟨haSp, hab⟩ := Finset.mem_filter.mp ha
        exact Finset.mem_filter.mpr ⟨(hSp a haSp).1, (hSp a haSp).2.1, (hcp_iff a).mp hab⟩
      have h1 : (Sp_hit.card : ℝ) ≤ (((Icc 1 N).filter (fun a => (a % 25 ≠ 7 ∧ a % 25 ≠ 18) ∧ a % (p * p) = cp)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
      have h2 := E.card_IsStar_psq_le (N := N) hp hp13 hcp
      linarith [show (23 / 25 : ℝ) * (N : ℝ) / (p : ℝ) ^ 2 = (23 / 25 : ℝ) * ((N : ℝ) / (p : ℝ) ^ 2) by ring]
    have hcp_eq : cp = r₁ ∨ cp = r₂ := by
      have h0 := (hcp_iff a0).mp ha0b
      rcases hroots a0 (hSp a0 ha0Sp).2.2 with h1 | h2
      · left; omega
      · right; omega
    have hmiss_single : ∃ r_oth : ℕ, ∀ a ∈ Sp_miss, a % (p * p) = r_oth := by
      rcases hcp_eq with rfl | rfl
      · refine ⟨r₂, fun a ha => ?_⟩
        have ⟨haSp, hnb⟩ := Finset.mem_filter.mp ha
        rcases hroots a (hSp a haSp).2.2 with h1 | h2
        · exact absurd ((hcp_iff a).mpr h1) hnb
        · exact h2
      · refine ⟨r₁, fun a ha => ?_⟩
        have ⟨haSp, hnb⟩ := Finset.mem_filter.mp ha
        rcases hroots a (hSp a haSp).2.2 with h1 | h2
        · exact h1
        · exact absurd ((hcp_iff a).mpr h2) hnb
    obtain ⟨r_oth, hroth⟩ := hmiss_single
    have hSr_eq : Sp_miss.filter (fun a => a % (p * p) = r_oth) = Sp_miss :=
      Finset.filter_true_of_mem hroth
    have h1 := h_one_root r_oth
    rw [hSr_eq] at h1
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hhit_ne
    have hhit0 : (Sp_hit.card : ℝ) = 0 := by simp [hhit_ne]
    let S_r1 := Sp_miss.filter (fun a => a % (p * p) = r₁)
    let S_r2 := Sp_miss.filter (fun a => a % (p * p) = r₂)
    have hsubM : Sp_miss ⊆ S_r1 ∪ S_r2 := fun a ha => by
      have haSp := (Finset.mem_filter.mp ha).1
      rcases hroots a (hSp a haSp).2.2 with h1 | h2
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ha, h1⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ha, h2⟩)
    have h5_split : (Sp_miss.filter (fun a => 25 ∣ a * b + 1)).card ≤
        (S_r1.filter (fun a => 25 ∣ a * b + 1)).card + (S_r2.filter (fun a => 25 ∣ a * b + 1)).card := by
      have hs : Sp_miss.filter (fun a => 25 ∣ a * b + 1) ⊆
          (S_r1.filter (fun a => 25 ∣ a * b + 1)) ∪ (S_r2.filter (fun a => 25 ∣ a * b + 1)) := fun a ha => by
        have ⟨haM, h25⟩ := Finset.mem_filter.mp ha
        rcases Finset.mem_union.mp (hsubM haM) with h1 | h2
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h1, h25⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h2, h25⟩)
      exact (Finset.card_le_card hs).trans (Finset.card_union_le _ _)
    have hQ_split : ∑ q ∈ Q_sm, (Sp_miss.filter (fun a => q * q ∣ a * b + 1)).card ≤
        (∑ q ∈ Q_sm, (S_r1.filter (fun a => q * q ∣ a * b + 1)).card) +
        (∑ q ∈ Q_sm, (S_r2.filter (fun a => q * q ∣ a * b + 1)).card) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro q _
      have hs : Sp_miss.filter (fun a => q * q ∣ a * b + 1) ⊆
          (S_r1.filter (fun a => q * q ∣ a * b + 1)) ∪ (S_r2.filter (fun a => q * q ∣ a * b + 1)) := fun a ha => by
        have ⟨haM, hqd⟩ := Finset.mem_filter.mp ha
        rcases Finset.mem_union.mp (hsubM haM) with h1 | h2
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h1, hqd⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h2, hqd⟩)
      exact (Finset.card_le_card hs).trans (Finset.card_union_le _ _)
    have h5R : ((Sp_miss.filter (fun a => 25 ∣ a * b + 1)).card : ℝ) ≤
        ((S_r1.filter (fun a => 25 ∣ a * b + 1)).card : ℝ) + ((S_r2.filter (fun a => 25 ∣ a * b + 1)).card : ℝ) := by
      exact_mod_cast h5_split
    have hQR : ((∑ q ∈ Q_sm, (Sp_miss.filter (fun a => q * q ∣ a * b + 1)).card : ℕ) : ℝ) ≤
        ((∑ q ∈ Q_sm, (S_r1.filter (fun a => q * q ∣ a * b + 1)).card : ℕ) : ℝ) +
        ((∑ q ∈ Q_sm, (S_r2.filter (fun a => q * q ∣ a * b + 1)).card : ℕ) : ℝ) := by
      exact_mod_cast hQ_split
    have h1 := h_one_root r₁
    have h2 := h_one_root r₂
    have hNp : (5000000 : ℝ) / (29 : ℝ) ^ 2 ≤ (N : ℝ) / (p : ℝ) ^ 2 := by
      have hp_pos : (0 : ℝ) < (p : ℝ) ^ 2 := by positivity
      have hp29R : (p : ℝ) ^ 2 ≤ (29 : ℝ) ^ 2 := by
        have : (p : ℝ) ≤ 29 := by exact_mod_cast hp29
        nlinarith
      have hNloR : (5000000 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNlo.le
      rw [div_le_div_iff₀ (by norm_num) hp_pos]
      nlinarith
    have hpiR : (pi_sq : ℝ) ≤ 1900 := by exact_mod_cast hpi_sq
    linarith


end OMA.P_Erdos848_R1_H2_R1_H1

end Middle848

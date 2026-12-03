import P848DMiddle64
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
structure VerifiedEngine where
  
  pi_32k : ∀ {X : ℕ}, 32768 ≤ X → 60 * (Nat.primesLE X).card ≤ 8 * X + 60 * 428
  pi_32k_mod4 : ∀ {X : ℕ}, 32768 ≤ X → 60 * ((Nat.primesLE X).filter (fun p => p % 4 = 1)).card + 60 * 1338 ≤ 8 * X
  pi_3162 : (Nat.primesLE 3162).card ≤ 446
  pi_4096 : (Nat.primesLE 4096).card ≤ 564
  pi_8192 : (Nat.primesLE 8192).card ≤ 1028
  pi_16384 : (Nat.primesLE 16384).card ≤ 1900
  pi4_4096 : ((Nat.primesLE 4096).filter (fun p => p % 4 = 1)).card ≤ 276
  pi4_8192 : ((Nat.primesLE 8192).filter (fun p => p % 4 = 1)).card ≤ 509
  pi4_16384 : ((Nat.primesLE 16384).filter (fun p => p % 4 = 1)).card ≤ 941
  pi4_32768 : ((Nat.primesLE 32768).filter (fun p => p % 4 = 1)).card ≤ 1746
  pi4_wheel60 : ∀ {X : ℕ}, 32768 ≤ X →
    ((Nat.primesLE X).filter (fun p => 32768 < p ∧ p % 4 = 1)).card ≤ 8 * ((X - 32768) / 60 + 1)
  
  exists_prime_sq_dvd : ∀ {n : ℕ}, ¬ Squarefree n → ∃ p, p.Prime ∧ p * p ∣ n
  not_sq_dvd_of_dvd : ∀ {p a b : ℕ}, p.Prime → p ∣ b → ¬ p * p ∣ a * b + 1
  prime_sq_dvd_mul_add_one_iff : ∀ {p b : ℕ}, p.Prime → ¬ p ∣ b → ∃ c < p * p, ∀ a, p * p ∣ a * b + 1 ↔ a % (p * p) = c
  card_Icc_mod_le : ∀ (N m r : ℕ), ((Finset.Icc 1 N).filter (fun a => a % m = r)).card ≤ N / m + 1
  card_Icc_mod_le_one : ∀ {N m r : ℕ}, N < m → ((Finset.Icc 1 N).filter (fun a => a % m = r)).card ≤ 1
  card_Icc_mod_coprime_le : ∀ {N m₁ m₂ r₁ r₂ : ℕ}, Nat.Coprime m₁ m₂ →
    ((Finset.Icc 1 N).filter (fun a => a % m₁ = r₁ ∧ a % m₂ = r₂)).card ≤ N / (m₁ * m₂) + 1
  c7_lower : ∀ (N : ℕ), (N - 7) / 25 ≤ ((Finset.Icc 1 N).filter (fun a => a % 25 = 7)).card
  crt_237_union_le : ∀ (N r c₂ c₃ c₇ : ℕ), r < 25 → c₂ < 4 → c₃ < 9 → c₇ < 49 →
    ((Finset.Icc 1 N).filter (fun a => a % 25 = r ∧ (a % 4 = c₂ ∨ a % 9 = c₃ ∨ a % 49 = c₇))).card ≤
      612 * (N / 44100 + 1)
  crt_23_union_le : ∀ (N r c₂ c₃ : ℕ), r < 25 → c₂ < 4 → c₃ < 9 →
    ((Finset.Icc 1 N).filter (fun a => a % 25 = r ∧ (a % 4 = c₂ ∨ a % 9 = c₃))).card ≤
      12 * (N / 900 + 1)
  sum_ge11 : ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ 11 ≤ p) → ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 317 / 10000
  sum_no25 : ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 5) → ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 1632 / 10000
  sum_no35 : ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ p ≠ 3 ∧ p ≠ 5) → ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 3021 / 10000
  sum_1m4_ge13 : ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ p % 4 = 1 ∧ 13 ≤ p) → ∑ p ∈ P, (2 : ℝ) / (p : ℝ) ^ 2 ≤ 286 / 10000
  sum_1m4_ge29 : ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ p % 4 = 1 ∧ 29 ≤ p) → ∑ p ∈ P, (2 : ℝ) / (p : ℝ) ^ 2 ≤ 98 / 10000
  sum_1m4_le400 : ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ p % 4 = 1 ∧ 13 ≤ p ∧ p ≤ 400) → ∑ p ∈ P, (2 : ℝ) / (p : ℝ) ^ 2 ≤ 273 / 10000
  sum_1m4_37_400 : ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ p % 4 = 1 ∧ 37 ≤ p ∧ p ≤ 400) → ∑ p ∈ P, (2 : ℝ) / (p : ℝ) ^ 2 ≤ 62 / 10000
  sum_1m4_gt400 : ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ p % 4 = 1 ∧ 401 ≤ p) → ∑ p ∈ P, (2 : ℝ) / (p : ℝ) ^ 2 ≤ 1 / 792
  pi4_400 : ((Nat.primesLE 400).filter (fun p => p % 4 = 1 ∧ 13 ≤ p)).card ≤ 36
  pi4_37_400 : ((Nat.primesLE 400).filter (fun p => p % 4 = 1 ∧ 37 ≤ p)).card ≤ 33
  
  large_mod25_cop : ∀ {N K b : ℕ} (S : Finset ℕ), 5000000 < N → N < 160000000 →
    b ∈ Icc 1 N → ¬ 2 ∣ b → ¬ 3 ∣ b → ¬ 5 ∣ b →
    (∀ a ∈ S, a ∈ Icc 1 N ∧ (a * b + 1) % 25 = 2 ∧
      (∃ p, p.Prime ∧ N < K * p ∧ p * p ∣ a * b + 1) ∧
      (∀ q, q.Prime → K * q ≤ N → ¬ q * q ∣ a * b + 1)) →
    (N ≤ 10000000 → K = 40 → S.card ≤ 6528) ∧
    (N ≤ 40000000 → K = 40 → S.card ≤ 13024) ∧
    (K = 48 → S.card ≤ 37440)
  large_mod25_even : ∀ {N K b : ℕ} (S : Finset ℕ), 5000000 < N → N < 160000000 →
    b ∈ Icc 1 N → 2 ∣ b → ¬ 5 ∣ b →
    (∀ a ∈ S, a ∈ Icc 1 N ∧ (a * b + 1) % 25 = 2 ∧
      (∃ p, p.Prime ∧ N < K * p ∧ p * p ∣ a * b + 1) ∧
      (∀ q, q.Prime → K * q ≤ N → ¬ q * q ∣ a * b + 1)) →
    (N ≤ 10000000 → K = 40 → S.card ≤ 8896) ∧
    (N ≤ 40000000 → K = 40 → S.card ≤ 17792) ∧
    (K = 48 → S.card ≤ 49920)
  large_mod25_div3 : ∀ {N K b : ℕ} (S : Finset ℕ), 5000000 < N → N < 160000000 →
    b ∈ Icc 1 N → ¬ 2 ∣ b → 3 ∣ b → ¬ 5 ∣ b →
    (∀ a ∈ S, a ∈ Icc 1 N ∧ (a * b + 1) % 25 = 2 ∧
      (∃ p, p.Prime ∧ N < K * p ∧ p * p ∣ a * b + 1) ∧
      (∀ q, q.Prime → K * q ≤ N → ¬ q * q ∣ a * b + 1)) →
    (N ≤ 10000000 → K = 40 → S.card ≤ 4928) ∧
    (N ≤ 40000000 → K = 40 → S.card ≤ 10112) ∧
    (K = 48 → S.card ≤ 28288)
  large_any_odd : ∀ {N K b : ℕ} (S : Finset ℕ), 5000000 < N → N < 160000000 →
    b ∈ Icc 1 N → ¬ 2 ∣ b →
    (∀ a ∈ S, a ∈ Icc 1 N ∧
      (∃ p, p.Prime ∧ N < K * p ∧ p * p ∣ a * b + 1) ∧
      (∀ q, q.Prime → K * q ≤ N → ¬ q * q ∣ a * b + 1)) →
    (N ≤ 10000000 → K = 40 → S.card ≤ 8240) ∧
    (N ≤ 40000000 → K = 40 → S.card ≤ 16480) ∧
    (K = 48 → S.card ≤ 46944)
  large_any_even : ∀ {N K b : ℕ} (S : Finset ℕ), 5000000 < N → N < 160000000 →
    b ∈ Icc 1 N → 2 ∣ b →
    (∀ a ∈ S, a ∈ Icc 1 N ∧
      (∃ p, p.Prime ∧ N < K * p ∧ p * p ∣ a * b + 1) ∧
      (∀ q, q.Prime → K * q ≤ N → ¬ q * q ∣ a * b + 1)) →
    (N ≤ 10000000 → K = 40 → S.card ≤ 12416) ∧
    (N ≤ 40000000 → K = 40 → S.card ≤ 24320) ∧
    (K = 48 → S.card ≤ 66496)
  diag_prime_mod4_ge13 : ∀ {a p : ℕ}, (a % 25 ≠ 7 ∧ a % 25 ≠ 18) → p.Prime → p * p ∣ a * a + 1 → p % 4 = 1 ∧ 13 ≤ p
  diag_two_roots : ∀ {p : ℕ}, p.Prime → p ≠ 2 → ∃ r₁ r₂ : ℕ, ∀ a, p * p ∣ a * a + 1 → a % (p * p) = r₁ ∨ a % (p * p) = r₂
  diag_single_root : ∀ {N p : ℕ}, p.Prime → p ≠ 2 → 2 * N < p * p → ((Finset.Icc 1 N).filter (fun a => p * p ∣ a * a + 1)).card ≤ 1
  card_IsStar_mod4_psq_le : ∀ {N p r c : ℕ}, p.Prime → 13 ≤ p → r < 4 → c < p * p →
    (((Finset.Icc 1 N).filter (fun a => (a % 25 ≠ 7 ∧ a % 25 ≠ 18) ∧ a % 4 = r ∧ a % (p * p) = c)).card : ℝ) ≤
      (23 / 100 : ℝ) * (N : ℝ) / (p : ℝ) ^ 2 + 5
  card_IsStar_psq_le : ∀ {N p c : ℕ}, p.Prime → 13 ≤ p → c < p * p →
    (((Finset.Icc 1 N).filter (fun a => (a % 25 ≠ 7 ∧ a % 25 ≠ 18) ∧ a % (p * p) = c)).card : ℝ) ≤
      (23 / 25 : ℝ) * (N : ℝ) / (p : ℝ) ^ 2 + 5
  diag_large_120 : ∀ {N : ℕ} (S : Finset ℕ), 5000000 < N →
    (∀ a ∈ S, a ∈ Icc 1 N ∧ (a % 25 ≠ 7 ∧ a % 25 ≠ 18) ∧
      (∃ p, p.Prime ∧ N < 120 * p ∧ p * p ∣ a * a + 1) ∧
      (∀ q, q.Prime → 120 * q ≤ N → ¬ q * q ∣ a * a + 1)) →
    S.card ≤ 3744

open scoped Classical

lemma nat_div_le_real (a b : ℕ) (hb : 0 < b) : ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  rw [le_div_iff₀ (by exact_mod_cast hb)]
  exact_mod_cast Nat.div_mul_le_self a b

lemma split_by_small_primes (E : VerifiedEngine) {N K b : ℕ} (hK : 0 < K) (S : Finset ℕ)
    (hS : ∀ a ∈ S, a ∈ Icc 1 N ∧ ¬ Squarefree (a * b + 1))
    (P_ok : ℕ → Prop) [DecidablePred P_ok]
    (hPok : ∀ a ∈ S, ∀ p, p.Prime → p * p ∣ a * b + 1 → P_ok p) :
    let Q := (Nat.primesLE (N / K)).filter (fun p => ¬ p ∣ b ∧ P_ok p)
    let S_large := S.filter (fun a => ∀ q, q.Prime → K * q ≤ N → ¬ q * q ∣ a * b + 1)
    S.card ≤ (∑ p ∈ Q, (S.filter (fun a => p * p ∣ a * b + 1)).card) + S_large.card ∧
    (∀ a ∈ S_large, a ∈ Icc 1 N ∧
      (∃ p, p.Prime ∧ N < K * p ∧ p * p ∣ a * b + 1) ∧
      (∀ q, q.Prime → K * q ≤ N → ¬ q * q ∣ a * b + 1)) := by
  intro Q S_large
  have hsub : S ⊆ (Q.biUnion (fun p => S.filter (fun a => p * p ∣ a * b + 1))) ∪ S_large := by
    intro a ha
    by_cases hsm : ∃ q, q.Prime ∧ K * q ≤ N ∧ q * q ∣ a * b + 1
    · obtain ⟨q, hq, hKq, hqd⟩ := hsm
      apply Finset.mem_union_left
      refine Finset.mem_biUnion.mpr ⟨q, ?_, Finset.mem_filter.mpr ⟨ha, hqd⟩⟩
      have hqle : q ≤ N / K := (Nat.le_div_iff_mul_le hK).mpr (by rw [mul_comm]; exact hKq)
      have hqnb : ¬ q ∣ b := fun hqb => E.not_sq_dvd_of_dvd hq hqb hqd
      exact Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hqle, hq⟩, hqnb, hPok a ha q hq hqd⟩
    · push Not at hsm
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ha, hsm⟩)
  have hcard : S.card ≤ (∑ p ∈ Q, (S.filter (fun a => p * p ∣ a * b + 1)).card) + S_large.card :=
    calc S.card ≤ ((Q.biUnion (fun p => S.filter (fun a => p * p ∣ a * b + 1))) ∪ S_large).card := Finset.card_le_card hsub
      _ ≤ (Q.biUnion (fun p => S.filter (fun a => p * p ∣ a * b + 1))).card + S_large.card := Finset.card_union_le _ _
      _ ≤ (∑ p ∈ Q, (S.filter (fun a => p * p ∣ a * b + 1)).card) + S_large.card := Nat.add_le_add_right Finset.card_biUnion_le _
  refine ⟨hcard, fun a ha => ?_⟩
  have ⟨haS, hno⟩ := Finset.mem_filter.mp ha
  have ⟨haI, hnsq⟩ := hS a haS
  obtain ⟨p, hp, hpd⟩ := E.exists_prime_sq_dvd hnsq
  have hbig : N < K * p := by
    by_contra hle; push Not at hle
    exact hno p hp hle hpd
  exact ⟨haI, ⟨p, hp, hbig, hpd⟩, hno⟩

lemma sum_Q_mod25_le (E : VerifiedEngine) {N b r : ℕ} {S_bound : ℝ} (Q : Finset ℕ)
    (hQ : ∀ p ∈ Q, p.Prime ∧ p ≠ 5 ∧ ¬ p ∣ b)
    (hsum : ∑ p ∈ Q, (1 : ℝ) / (p : ℝ) ^ 2 ≤ S_bound) :
    ((∑ p ∈ Q, ((Finset.Icc 1 N).filter (fun a => a % 25 = r ∧ p * p ∣ a * b + 1)).card : ℕ) : ℝ) ≤
      (N : ℝ) / 25 * S_bound + (Q.card : ℝ) := by
  rw [Nat.cast_sum]
  have hterm : ∀ p ∈ Q,
      (((Finset.Icc 1 N).filter (fun a => a % 25 = r ∧ p * p ∣ a * b + 1)).card : ℝ) ≤
        (N : ℝ) / 25 * ((1 : ℝ) / (p : ℝ) ^ 2) + 1 := by
    intro p hp
    have ⟨hpr, hne5, hnb⟩ := hQ p hp
    obtain ⟨c, _, hc⟩ := E.prime_sq_dvd_mul_add_one_iff hpr hnb
    have hcop : Nat.Coprime 25 (p * p) := by
      rw [show (25 : ℕ) = 5 ^ 2 by decide, ← pow_two]
      exact ((Nat.prime_five.coprime_iff_not_dvd.mpr (fun h => by
        rcases hpr.eq_one_or_self_of_dvd 5 h with h1 | h2 <;> omega)).pow_left 2).pow_right 2
    have hfilt : (Finset.Icc 1 N).filter (fun a => a % 25 = r ∧ p * p ∣ a * b + 1) =
        (Finset.Icc 1 N).filter (fun a => a % 25 = r ∧ a % (p * p) = c) := by
      ext a; simp [hc]
    rw [hfilt]
    have hle := E.card_Icc_mod_coprime_le (N := N) (r₁ := r) (r₂ := c) hcop
    have hleR : (((Finset.Icc 1 N).filter (fun a => a % 25 = r ∧ a % (p * p) = c)).card : ℝ) ≤
        ((N / (25 * (p * p)) : ℕ) : ℝ) + 1 := by exact_mod_cast hle
    have hdiv := nat_div_le_real N (25 * (p * p)) (Nat.mul_pos (by decide) (Nat.mul_pos hpr.pos hpr.pos))
    have heq : (N : ℝ) / ((25 * (p * p) : ℕ) : ℝ) = (N : ℝ) / 25 * ((1 : ℝ) / (p : ℝ) ^ 2) := by
      push_cast; ring
    linarith
  calc ∑ p ∈ Q, (((Finset.Icc 1 N).filter (fun a => a % 25 = r ∧ p * p ∣ a * b + 1)).card : ℝ)
      ≤ ∑ p ∈ Q, ((N : ℝ) / 25 * ((1 : ℝ) / (p : ℝ) ^ 2) + 1) := Finset.sum_le_sum hterm
    _ = (N : ℝ) / 25 * (∑ p ∈ Q, (1 : ℝ) / (p : ℝ) ^ 2) + (Q.card : ℝ) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp
    _ ≤ (N : ℝ) / 25 * S_bound + (Q.card : ℝ) := by
        have hNnn : (0 : ℝ) ≤ (N : ℝ) / 25 := by positivity
        nlinarith

lemma pi_NK_real (E : VerifiedEngine) {N K : ℕ} (hK : 0 < K) (h32 : 32768 ≤ N / K) :
    ((Nat.primesLE (N / K)).card : ℝ) ≤ (2 / 15 : ℝ) * ((N : ℝ) / (K : ℝ)) + 428 := by
  have h1 := E.pi_32k h32
  have h1R : (60 : ℝ) * ((Nat.primesLE (N / K)).card : ℝ) ≤ 8 * ((N / K : ℕ) : ℝ) + 60 * 428 := by exact_mod_cast h1
  have hdiv := nat_div_le_real N K hK
  linarith

lemma one_class_caseIb (E : VerifiedEngine) {N b r : ℕ} (hNlo : 5000000 < N) (hNhi : N < 160000000)
    (hb : b ∈ Icc 1 N) (h5 : ¬ 5 ∣ b) (hr : r < 25) (hprod : (r * b + 1) % 25 = 2) :
    2 * ((Finset.Icc 1 N).filter (fun a => a % 25 = r ∧ ¬ Squarefree (a * b + 1))).card ≤ (N - 7) / 25 := by
  let S := (Finset.Icc 1 N).filter (fun a => a % 25 = r ∧ ¬ Squarefree (a * b + 1))
  change 2 * S.card ≤ (N - 7) / 25
  have hmod2 : ∀ a ∈ S, (a * b + 1) % 25 = 2 := by
    intro a ha
    have har : a % 25 = r := (Finset.mem_filter.mp ha).2.1
    have h1 : (a * b + 1) % 25 = ((a % 25) * (b % 25) + 1) % 25 := by
      rw [Nat.add_mod, Nat.mul_mod]; simp [Nat.add_mod]
    have h2 : (r * b + 1) % 25 = (r * (b % 25) + 1) % 25 := by
      rw [Nat.add_mod, Nat.mul_mod]; simp [Nat.add_mod, Nat.mod_eq_of_lt hr]
    rw [h1, har, ← h2, hprod]
  have hno5 : ∀ a ∈ S, ∀ p, p.Prime → p * p ∣ a * b + 1 → p ≠ 5 := by
    intro a ha p _ hd h5'
    subst h5'
    have := Nat.mod_eq_zero_of_dvd hd
    have := hmod2 a ha
    omega
  suffices hR : (S.card : ℝ) ≤ (N : ℝ) / 50 - 2 by
    have hN7 : ((N : ℝ) - 32) / 25 ≤ (((N - 7) / 25 : ℕ) : ℝ) := by
      have h1 : N - 7 < ((N - 7) / 25) * 25 + 25 := Nat.lt_div_mul_add (by decide)
      have h2 : (N : ℝ) - 7 ≤ ((((N - 7) / 25) * 25 + 25 : ℕ) : ℝ) := by
        have : N - 7 ≤ ((N - 7) / 25) * 25 + 25 := h1.le
        have hcast : ((N - 7 : ℕ) : ℝ) ≤ (((N - 7) / 25 * 25 + 25 : ℕ) : ℝ) := by exact_mod_cast this
        rw [Nat.cast_sub (by omega)] at hcast; simpa using hcast
      push_cast at h2; linarith
    have hgoalR : (2 * S.card : ℝ) ≤ (((N - 7) / 25 : ℕ) : ℝ) := by linarith
    exact_mod_cast hgoalR
  have hK_bound : ∀ K : ℕ, (K = 40 ∧ N ≤ 40000000 ∨ K = 48 ∧ 40000000 < N) → (S.card : ℝ) ≤ (N : ℝ) / 50 - 2 := by
    intro K hKspec
    have hKpos : 0 < K := by rcases hKspec with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
    have h32 : 32768 ≤ N / K := by rcases hKspec with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
    have hpi := pi_NK_real E hKpos h32
    by_cases h2b : 2 ∣ b
    · 
      have hsplit := split_by_small_primes E (K := K) hKpos S
        (fun a ha => ⟨(Finset.mem_filter.mp ha).1, (Finset.mem_filter.mp ha).2.2⟩)
        (fun p => p ≠ 2 ∧ p ≠ 5)
        (fun a ha p hp hd => ⟨fun h2 => E.not_sq_dvd_of_dvd (h2 ▸ hp) h2b (h2 ▸ hd), hno5 a ha p hp hd⟩)
      let Q := (Nat.primesLE (N / K)).filter (fun p => ¬ p ∣ b ∧ p ≠ 2 ∧ p ≠ 5)
      let S_large := S.filter (fun a => ∀ q, q.Prime → K * q ≤ N → ¬ q * q ∣ a * b + 1)
      have hsumQ : ((∑ p ∈ Q, (S.filter (fun a => p * p ∣ a * b + 1)).card : ℕ) : ℝ) ≤
          (N : ℝ) / 25 * (1632 / 10000 : ℝ) + (Q.card : ℝ) := by
        have hle_sum : ∑ p ∈ Q, (S.filter (fun a => p * p ∣ a * b + 1)).card ≤
            ∑ p ∈ Q, ((Finset.Icc 1 N).filter (fun a => a % 25 = r ∧ p * p ∣ a * b + 1)).card :=
          Finset.sum_le_sum fun p _ => Finset.card_le_card fun a ha => by
            have ⟨haS, hpd⟩ := Finset.mem_filter.mp ha
            exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp haS).1, (Finset.mem_filter.mp haS).2.1, hpd⟩
        have hleR : ((∑ p ∈ Q, (S.filter (fun a => p * p ∣ a * b + 1)).card : ℕ) : ℝ) ≤
            ((∑ p ∈ Q, ((Finset.Icc 1 N).filter (fun a => a % 25 = r ∧ p * p ∣ a * b + 1)).card : ℕ) : ℝ) := by
          exact_mod_cast hle_sum
        refine hleR.trans (sum_Q_mod25_le E Q ?_ (E.sum_no25 Q ?_))
        · intro p hp
          have ⟨hm, hnb, h2, h5'⟩ := Finset.mem_filter.mp hp
          exact ⟨(Nat.mem_primesLE.mp hm).2, h5', hnb⟩
        · intro p hp
          have ⟨hm, _, h2, h5'⟩ := Finset.mem_filter.mp hp
          exact ⟨(Nat.mem_primesLE.mp hm).2, h2, h5'⟩
      have hQle : (Q.card : ℝ) ≤ ((Nat.primesLE (N / K)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
      have hSL := E.large_mod25_even (K := K) S_large hNlo hNhi hb h2b h5 (fun a ha => by
        have ⟨haI, hex, hno⟩ := hsplit.2 a ha
        exact ⟨haI, hmod2 a (Finset.mem_filter.mp ha).1, hex, hno⟩)
      have hScardR : (S.card : ℝ) ≤ ((∑ p ∈ Q, (S.filter (fun a => p * p ∣ a * b + 1)).card : ℕ) : ℝ) + (S_large.card : ℝ) := by
        exact_mod_cast hsplit.1
      rcases hKspec with ⟨rfl, hN40⟩ | ⟨rfl, hN40⟩
      · by_cases hN10 : N ≤ 10000000
        · have hR : (S_large.card : ℝ) ≤ 8896 := by exact_mod_cast hSL.1 hN10 rfl
          have hNloR : (5000000 : ℝ) < N := by exact_mod_cast hNlo
          linarith
        · have hR : (S_large.card : ℝ) ≤ 17792 := by exact_mod_cast hSL.2.1 hN40 rfl
          have hN10R : (10000000 : ℝ) < N := by exact_mod_cast (show 10000000 < N by omega)
          linarith
      · have hR : (S_large.card : ℝ) ≤ 49920 := by exact_mod_cast hSL.2.2 rfl
        have hN40R : (40000000 : ℝ) < N := by exact_mod_cast hN40
        linarith
    · by_cases h3b : 3 ∣ b
      · 
        have hsplit := split_by_small_primes E (K := K) hKpos S
          (fun a ha => ⟨(Finset.mem_filter.mp ha).1, (Finset.mem_filter.mp ha).2.2⟩)
          (fun p => p ≠ 3 ∧ p ≠ 5)
          (fun a ha p hp hd => ⟨fun h3 => E.not_sq_dvd_of_dvd (h3 ▸ hp) h3b (h3 ▸ hd), hno5 a ha p hp hd⟩)
        let Q := (Nat.primesLE (N / K)).filter (fun p => ¬ p ∣ b ∧ p ≠ 3 ∧ p ≠ 5)
        let S_large := S.filter (fun a => ∀ q, q.Prime → K * q ≤ N → ¬ q * q ∣ a * b + 1)
        have hsumQ : ((∑ p ∈ Q, (S.filter (fun a => p * p ∣ a * b + 1)).card : ℕ) : ℝ) ≤
            (N : ℝ) / 25 * (3021 / 10000 : ℝ) + (Q.card : ℝ) := by
          have hle_sum : ∑ p ∈ Q, (S.filter (fun a => p * p ∣ a * b + 1)).card ≤
              ∑ p ∈ Q, ((Finset.Icc 1 N).filter (fun a => a % 25 = r ∧ p * p ∣ a * b + 1)).card :=
            Finset.sum_le_sum fun p _ => Finset.card_le_card fun a ha => by
              have ⟨haS, hpd⟩ := Finset.mem_filter.mp ha
              exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp haS).1, (Finset.mem_filter.mp haS).2.1, hpd⟩
          have hleR : ((∑ p ∈ Q, (S.filter (fun a => p * p ∣ a * b + 1)).card : ℕ) : ℝ) ≤
              ((∑ p ∈ Q, ((Finset.Icc 1 N).filter (fun a => a % 25 = r ∧ p * p ∣ a * b + 1)).card : ℕ) : ℝ) := by
            exact_mod_cast hle_sum
          refine hleR.trans (sum_Q_mod25_le E Q ?_ (E.sum_no35 Q ?_))
          · intro p hp; have ⟨hm, hnb, h3, h5'⟩ := Finset.mem_filter.mp hp; exact ⟨(Nat.mem_primesLE.mp hm).2, h5', hnb⟩
          · intro p hp; have ⟨hm, _, h3, h5'⟩ := Finset.mem_filter.mp hp; exact ⟨(Nat.mem_primesLE.mp hm).2, h3, h5'⟩
        have hQle : (Q.card : ℝ) ≤ ((Nat.primesLE (N / K)).card : ℝ) := by
          exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
        have hSL := E.large_mod25_div3 (K := K) S_large hNlo hNhi hb h2b h3b h5 (fun a ha => by
          have ⟨haI, hex, hno⟩ := hsplit.2 a ha
          exact ⟨haI, hmod2 a (Finset.mem_filter.mp ha).1, hex, hno⟩)
        have hScardR : (S.card : ℝ) ≤ ((∑ p ∈ Q, (S.filter (fun a => p * p ∣ a * b + 1)).card : ℕ) : ℝ) + (S_large.card : ℝ) := by
          exact_mod_cast hsplit.1
        rcases hKspec with ⟨rfl, hN40⟩ | ⟨rfl, hN40⟩
        · by_cases hN10 : N ≤ 10000000
          · have hR : (S_large.card : ℝ) ≤ 4928 := by exact_mod_cast hSL.1 hN10 rfl
            have hNloR : (5000000 : ℝ) < N := by exact_mod_cast hNlo
            linarith
          · have hR : (S_large.card : ℝ) ≤ 10112 := by exact_mod_cast hSL.2.1 hN40 rfl
            have hN10R : (10000000 : ℝ) < N := by exact_mod_cast (show 10000000 < N by omega)
            linarith
        · have hR : (S_large.card : ℝ) ≤ 28288 := by exact_mod_cast hSL.2.2 rfl
          have hN40R : (40000000 : ℝ) < N := by exact_mod_cast hN40
          linarith
      · 
        obtain ⟨c₂, hc₂, hc₂_iff⟩ := E.prime_sq_dvd_mul_add_one_iff Nat.prime_two h2b
        obtain ⟨c₃, hc₃, hc₃_iff⟩ := E.prime_sq_dvd_mul_add_one_iff Nat.prime_three h3b
        by_cases h7b : 7 ∣ b
        · 
          let S_23 := S.filter (fun a => 4 ∣ a * b + 1 ∨ 9 ∣ a * b + 1)
          let S_ge11 := S.filter (fun a => ¬ (4 ∣ a * b + 1 ∨ 9 ∣ a * b + 1))
          have hpart : S.card = S_23.card + S_ge11.card := (Finset.card_filter_add_card_filter_not _).symm
          have h23_card : S_23.card ≤ 12 * (N / 900 + 1) := by
            have hsub : S_23 ⊆ (Finset.Icc 1 N).filter (fun a => a % 25 = r ∧ (a % 4 = c₂ ∨ a % 9 = c₃)) := by
              intro a ha
              have ⟨haS, hor⟩ := Finset.mem_filter.mp ha
              refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp haS).1, (Finset.mem_filter.mp haS).2.1, ?_⟩
              rcases hor with h4 | h9
              · exact Or.inl ((hc₂_iff a).mp h4)
              · exact Or.inr ((hc₃_iff a).mp h9)
            exact (Finset.card_le_card hsub).trans (E.crt_23_union_le N r c₂ c₃ hr hc₂ hc₃)
          have hsplit := split_by_small_primes E (K := K) hKpos S_ge11
            (fun a ha => ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1, (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2.2⟩)
            (fun p => 11 ≤ p)
            (fun a ha p hp hd => by
              have ⟨haS, hno23⟩ := Finset.mem_filter.mp ha
              have hne5 := hno5 a haS p hp hd
              have hne2 : p ≠ 2 := fun h => hno23 (Or.inl (by simpa [h] using hd))
              have hne3 : p ≠ 3 := fun h => hno23 (Or.inr (by simpa [h] using hd))
              have hne7 : p ≠ 7 := fun h => E.not_sq_dvd_of_dvd (h ▸ hp) h7b (h ▸ hd)
              by_contra hlt; push Not at hlt
              have : p ≤ 10 := by omega
              interval_cases p <;> first | omega | exact absurd hp (by decide))
          let Q := (Nat.primesLE (N / K)).filter (fun p => ¬ p ∣ b ∧ 11 ≤ p)
          let S_large := S_ge11.filter (fun a => ∀ q, q.Prime → K * q ≤ N → ¬ q * q ∣ a * b + 1)
          have hsumQ : ((∑ p ∈ Q, (S_ge11.filter (fun a => p * p ∣ a * b + 1)).card : ℕ) : ℝ) ≤
              (N : ℝ) / 25 * (317 / 10000 : ℝ) + (Q.card : ℝ) := by
            have hle_sum : ∑ p ∈ Q, (S_ge11.filter (fun a => p * p ∣ a * b + 1)).card ≤
                ∑ p ∈ Q, ((Finset.Icc 1 N).filter (fun a => a % 25 = r ∧ p * p ∣ a * b + 1)).card :=
              Finset.sum_le_sum fun p _ => Finset.card_le_card fun a ha => by
                have ⟨ha1, hpd⟩ := Finset.mem_filter.mp ha
                have haS := (Finset.mem_filter.mp ha1).1
                exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp haS).1, (Finset.mem_filter.mp haS).2.1, hpd⟩
            have hleR : ((∑ p ∈ Q, (S_ge11.filter (fun a => p * p ∣ a * b + 1)).card : ℕ) : ℝ) ≤
                ((∑ p ∈ Q, ((Finset.Icc 1 N).filter (fun a => a % 25 = r ∧ p * p ∣ a * b + 1)).card : ℕ) : ℝ) := by
              exact_mod_cast hle_sum
            refine hleR.trans (sum_Q_mod25_le E Q ?_ (E.sum_ge11 Q ?_))
            · intro p hp; have ⟨hm, hnb, h11⟩ := Finset.mem_filter.mp hp; exact ⟨(Nat.mem_primesLE.mp hm).2, by omega, hnb⟩
            · intro p hp; have ⟨hm, _, h11⟩ := Finset.mem_filter.mp hp; exact ⟨(Nat.mem_primesLE.mp hm).2, h11⟩
          have hQle : (Q.card : ℝ) ≤ ((Nat.primesLE (N / K)).card : ℝ) := by
            exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
          have hSL := E.large_mod25_cop (K := K) S_large hNlo hNhi hb h2b h3b h5 (fun a ha => by
            have ⟨haI, hex, hno⟩ := hsplit.2 a ha
            exact ⟨haI, hmod2 a (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1, hex, hno⟩)
          have h23R : (S_23.card : ℝ) ≤ 12 * ((N : ℝ) / 900 + 1) := by
            have h1 : (S_23.card : ℝ) ≤ 12 * (((N / 900 : ℕ) : ℝ) + 1) := by exact_mod_cast h23_card
            have h2 := nat_div_le_real N 900 (by decide)
            linarith
          have hScardR : (S.card : ℝ) ≤ (S_23.card : ℝ) + ((∑ p ∈ Q, (S_ge11.filter (fun a => p * p ∣ a * b + 1)).card : ℕ) : ℝ) + (S_large.card : ℝ) := by
            have hsp : S_ge11.card ≤ (∑ p ∈ Q, (S_ge11.filter (fun a => p * p ∣ a * b + 1)).card) + S_large.card := hsplit.1
            have : S.card ≤ S_23.card + (∑ p ∈ Q, (S_ge11.filter (fun a => p * p ∣ a * b + 1)).card) + S_large.card := by omega
            exact_mod_cast this
          rcases hKspec with ⟨rfl, hN40⟩ | ⟨rfl, hN40⟩
          · by_cases hN10 : N ≤ 10000000
            · have hR : (S_large.card : ℝ) ≤ 6528 := by exact_mod_cast hSL.1 hN10 rfl
              have hNloR : (5000000 : ℝ) < N := by exact_mod_cast hNlo
              linarith
            · have hR : (S_large.card : ℝ) ≤ 13024 := by exact_mod_cast hSL.2.1 hN40 rfl
              have hN10R : (10000000 : ℝ) < N := by exact_mod_cast (show 10000000 < N by omega)
              linarith
          · have hR : (S_large.card : ℝ) ≤ 37440 := by exact_mod_cast hSL.2.2 rfl
            have hN40R : (40000000 : ℝ) < N := by exact_mod_cast hN40
            linarith
        · 
          obtain ⟨c₇, hc₇, hc₇_iff⟩ := E.prime_sq_dvd_mul_add_one_iff (by decide : Nat.Prime 7) h7b
          let S_237 := S.filter (fun a => 4 ∣ a * b + 1 ∨ 9 ∣ a * b + 1 ∨ 49 ∣ a * b + 1)
          let S_ge11 := S.filter (fun a => ¬ (4 ∣ a * b + 1 ∨ 9 ∣ a * b + 1 ∨ 49 ∣ a * b + 1))
          have hpart : S.card = S_237.card + S_ge11.card := (Finset.card_filter_add_card_filter_not _).symm
          have h237_card : S_237.card ≤ 612 * (N / 44100 + 1) := by
            have hsub : S_237 ⊆ (Finset.Icc 1 N).filter (fun a => a % 25 = r ∧ (a % 4 = c₂ ∨ a % 9 = c₃ ∨ a % 49 = c₇)) := by
              intro a ha
              have ⟨haS, hor⟩ := Finset.mem_filter.mp ha
              refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp haS).1, (Finset.mem_filter.mp haS).2.1, ?_⟩
              rcases hor with h4 | h9 | h49
              · exact Or.inl ((hc₂_iff a).mp h4)
              · exact Or.inr (Or.inl ((hc₃_iff a).mp h9))
              · exact Or.inr (Or.inr ((hc₇_iff a).mp h49))
            exact (Finset.card_le_card hsub).trans (E.crt_237_union_le N r c₂ c₃ c₇ hr hc₂ hc₃ hc₇)
          have hsplit := split_by_small_primes E (K := K) hKpos S_ge11
            (fun a ha => ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1, (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2.2⟩)
            (fun p => 11 ≤ p)
            (fun a ha p hp hd => by
              have ⟨haS, hno237⟩ := Finset.mem_filter.mp ha
              have hne5 := hno5 a haS p hp hd
              have hne2 : p ≠ 2 := fun h => hno237 (Or.inl (by simpa [h] using hd))
              have hne3 : p ≠ 3 := fun h => hno237 (Or.inr (Or.inl (by simpa [h] using hd)))
              have hne7 : p ≠ 7 := fun h => hno237 (Or.inr (Or.inr (by simpa [h] using hd)))
              by_contra hlt; push Not at hlt
              have : p ≤ 10 := by omega
              interval_cases p <;> first | omega | exact absurd hp (by decide))
          let Q := (Nat.primesLE (N / K)).filter (fun p => ¬ p ∣ b ∧ 11 ≤ p)
          let S_large := S_ge11.filter (fun a => ∀ q, q.Prime → K * q ≤ N → ¬ q * q ∣ a * b + 1)
          have hsumQ : ((∑ p ∈ Q, (S_ge11.filter (fun a => p * p ∣ a * b + 1)).card : ℕ) : ℝ) ≤
              (N : ℝ) / 25 * (317 / 10000 : ℝ) + (Q.card : ℝ) := by
            have hle_sum : ∑ p ∈ Q, (S_ge11.filter (fun a => p * p ∣ a * b + 1)).card ≤
                ∑ p ∈ Q, ((Finset.Icc 1 N).filter (fun a => a % 25 = r ∧ p * p ∣ a * b + 1)).card :=
              Finset.sum_le_sum fun p _ => Finset.card_le_card fun a ha => by
                have ⟨ha1, hpd⟩ := Finset.mem_filter.mp ha
                have haS := (Finset.mem_filter.mp ha1).1
                exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp haS).1, (Finset.mem_filter.mp haS).2.1, hpd⟩
            have hleR : ((∑ p ∈ Q, (S_ge11.filter (fun a => p * p ∣ a * b + 1)).card : ℕ) : ℝ) ≤
                ((∑ p ∈ Q, ((Finset.Icc 1 N).filter (fun a => a % 25 = r ∧ p * p ∣ a * b + 1)).card : ℕ) : ℝ) := by
              exact_mod_cast hle_sum
            refine hleR.trans (sum_Q_mod25_le E Q ?_ (E.sum_ge11 Q ?_))
            · intro p hp; have ⟨hm, hnb, h11⟩ := Finset.mem_filter.mp hp; exact ⟨(Nat.mem_primesLE.mp hm).2, by omega, hnb⟩
            · intro p hp; have ⟨hm, _, h11⟩ := Finset.mem_filter.mp hp; exact ⟨(Nat.mem_primesLE.mp hm).2, h11⟩
          have hQle : (Q.card : ℝ) ≤ ((Nat.primesLE (N / K)).card : ℝ) := by
            exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
          have hSL := E.large_mod25_cop (K := K) S_large hNlo hNhi hb h2b h3b h5 (fun a ha => by
            have ⟨haI, hex, hno⟩ := hsplit.2 a ha
            exact ⟨haI, hmod2 a (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1, hex, hno⟩)
          have h237R : (S_237.card : ℝ) ≤ 612 * ((N : ℝ) / 44100 + 1) := by
            have h1 : (S_237.card : ℝ) ≤ 612 * (((N / 44100 : ℕ) : ℝ) + 1) := by exact_mod_cast h237_card
            have h2 := nat_div_le_real N 44100 (by norm_num)
            linarith
          have hScardR : (S.card : ℝ) ≤ (S_237.card : ℝ) + ((∑ p ∈ Q, (S_ge11.filter (fun a => p * p ∣ a * b + 1)).card : ℕ) : ℝ) + (S_large.card : ℝ) := by
            have hsp : S_ge11.card ≤ (∑ p ∈ Q, (S_ge11.filter (fun a => p * p ∣ a * b + 1)).card) + S_large.card := hsplit.1
            have : S.card ≤ S_237.card + (∑ p ∈ Q, (S_ge11.filter (fun a => p * p ∣ a * b + 1)).card) + S_large.card := by omega
            exact_mod_cast this
          rcases hKspec with ⟨rfl, hN40⟩ | ⟨rfl, hN40⟩
          · by_cases hN10 : N ≤ 10000000
            · have hR : (S_large.card : ℝ) ≤ 6528 := by exact_mod_cast hSL.1 hN10 rfl
              have hNloR : (5000000 : ℝ) < N := by exact_mod_cast hNlo
              linarith
            · have hR : (S_large.card : ℝ) ≤ 13024 := by exact_mod_cast hSL.2.1 hN40 rfl
              have hN10R : (10000000 : ℝ) < N := by exact_mod_cast (show 10000000 < N by omega)
              linarith
          · have hR : (S_large.card : ℝ) ≤ 37440 := by exact_mod_cast hSL.2.2 rfl
            have hN40R : (40000000 : ℝ) < N := by exact_mod_cast hN40
            linarith
  by_cases hN40 : N ≤ 40000000
  · exact hK_bound 40 (Or.inl ⟨rfl, hN40⟩)
  · exact hK_bound 48 (Or.inr ⟨rfl, by omega⟩)


end OMA.P_Erdos848_R1_H2_R1_H1

end Middle848

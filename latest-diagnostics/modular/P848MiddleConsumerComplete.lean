import P848DBase

namespace Middle848
open scoped BigOperators Finset Nat.Prime Classical
namespace OMA.P_Erdos848_R1_H2_R1_H1
open Finset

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

private lemma nat_div_le_real (a b : ℕ) (hb : 0 < b) : ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  rw [le_div_iff₀ (by exact_mod_cast hb)]
  exact_mod_cast Nat.div_mul_le_self a b

private lemma split_by_small_primes (E : VerifiedEngine) {N K b : ℕ} (hK : 0 < K) (S : Finset ℕ)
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

private lemma sum_Q_mod25_le (E : VerifiedEngine) {N b r : ℕ} {S_bound : ℝ} (Q : Finset ℕ)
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

private lemma pi_NK_real (E : VerifiedEngine) {N K : ℕ} (hK : 0 < K) (h32 : 32768 ≤ N / K) :
    ((Nat.primesLE (N / K)).card : ℝ) ≤ (2 / 15 : ℝ) * ((N : ℝ) / (K : ℝ)) + 428 := by
  have h1 := E.pi_32k h32
  have h1R : (60 : ℝ) * ((Nat.primesLE (N / K)).card : ℝ) ≤ 8 * ((N / K : ℕ) : ℝ) + 60 * 428 := by exact_mod_cast h1
  have hdiv := nat_div_le_real N K hK
  linarith

private lemma one_class_caseIb (E : VerifiedEngine) {N b r : ℕ} (hNlo : 5000000 < N) (hNhi : N < 160000000)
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

private lemma not_four_dvd_of_even_or_same_odd {a b : ℕ}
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

private lemma not_25_dvd_of_isStar_7_18 {a b : ℕ}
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

private lemma sum_Q_classes_le (E : VerifiedEngine) {N b M : ℕ} (hM : 0 < M) (hM100 : M ∣ 100)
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

private lemma primes_sq_le_card (E : VerifiedEngine) {N : ℕ} (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime) :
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

private lemma primes4_2sq_le_card (E : VerifiedEngine) {N : ℕ} (Q : Finset ℕ)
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

private lemma vCount_mod4_le (E : VerifiedEngine) {N r : ℕ} (hNlo : 5000000 < N) (hNhi : N < 160000000)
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

private lemma caseIII2b_bound (E : VerifiedEngine) {N b b' r r₁ r₂ : ℕ}
    (hNlo : 5000000 < N) (hNhi : N < 160000000)
    (hb : b ∈ Icc 1 N) (hstar : b % 25 ≠ 7 ∧ b % 25 ≠ 18) (hbr : b % 4 = r) (hr : r = 1 ∨ r = 3)
    (hb' : b' ∈ Icc 1 N) (hbe' : b' % 2 = 0)
    (hr12 : (r₁ = 7 ∧ r₂ = 18 ∧ b' % 25 = 7) ∨ (r₁ = 18 ∧ r₂ = 7 ∧ b' % 25 = 18)) :
    ((Icc 1 N).filter (fun a => a % 25 = r₁ ∧ a % 4 = 4 - r)).card +
    ((Icc 1 N).filter (fun a => (a % 25 = r₁ ∧ (a % 4 = r ∨ a % 2 = 0)) ∧ ¬ Squarefree (a * b + 1))).card +
    ((Icc 1 N).filter (fun a => a % 25 = r₂ ∧ ¬ Squarefree (a * b' + 1))).card +
    ((Icc 1 N).filter (fun x => ((x % 25 ≠ 7 ∧ x % 25 ≠ 18) ∧ x % 4 = r) ∧ ¬ Squarefree (x * x + 1))).card ≤
    ((Icc 1 N).filter (fun a => a % 25 = 7)).card := by
  have hc7 := E.c7_lower N
  
  have hT1 : ((Icc 1 N).filter (fun a => a % 25 = r₁ ∧ a % 4 = 4 - r)).card ≤ N / 100 + 1 :=
    E.card_Icc_mod_coprime_le (by decide : Nat.Coprime 25 4)
  have hT1R : (((Icc 1 N).filter (fun a => a % 25 = r₁ ∧ a % 4 = 4 - r)).card : ℝ) ≤ (N : ℝ) / 100 + 1 := by
    have h1 : (((Icc 1 N).filter (fun a => a % 25 = r₁ ∧ a % 4 = 4 - r)).card : ℝ) ≤ ((N / 100 : ℕ) : ℝ) + 1 := by
      exact_mod_cast hT1
    linarith [nat_div_le_real N 100 (by decide)]
  
  let S2 := (Icc 1 N).filter (fun a => (a % 25 = r₁ ∧ (a % 4 = r ∨ a % 2 = 0)) ∧ ¬ Squarefree (a * b + 1))
  
  let S3 := (Icc 1 N).filter (fun a => a % 25 = r₂ ∧ ¬ Squarefree (a * b' + 1))
  
  let S4 := (Icc 1 N).filter (fun x => ((x % 25 ≠ 7 ∧ x % 25 ≠ 18) ∧ x % 4 = r) ∧ ¬ Squarefree (x * x + 1))
  have hb_odd : ¬ 2 ∣ b := by omega
  have hb'_even : 2 ∣ b' := Nat.dvd_of_mod_eq_zero hbe'
  have hb'_no5 : ¬ 5 ∣ b' := by rcases hr12 with ⟨_, _, h7⟩ | ⟨_, _, h18⟩ <;> omega
  have hS3_mod2 : ∀ a ∈ S3, (a * b' + 1) % 25 = 2 := by
    intro a ha
    have har2 : a % 25 = r₂ := (Finset.mem_filter.mp ha).2.1
    have h1 : (a * b' + 1) % 25 = ((a % 25) * (b' % 25) + 1) % 25 := by
      rw [Nat.add_mod, Nat.mul_mod]; simp [Nat.add_mod]
    rcases hr12 with ⟨_, rfl, h7⟩ | ⟨_, rfl, h18⟩
    · rw [h1, har2, h7]
    · rw [h1, har2, h18]
  have hS2_ok : ∀ a ∈ S2, ∀ p, p.Prime → p * p ∣ a * b + 1 → p ≠ 2 ∧ p ≠ 5 := by
    intro a ha p _ hd
    have ⟨_, ⟨har1, ha4⟩, _⟩ := Finset.mem_filter.mp ha
    refine ⟨fun h2 => ?_, fun h5 => ?_⟩
    · subst h2
      apply not_four_dvd_of_even_or_same_odd (a := a) (b := b) _ hd
      rcases ha4 with har | hae
      · rcases hr with rfl | rfl
        · exact Or.inr (Or.inr (Or.inl ⟨har, hbr⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨har, hbr⟩))
      · exact Or.inr (Or.inl hae)
    · subst h5
      have ha718 : a % 25 = 7 ∨ a % 25 = 18 := by rcases hr12 with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ <;> omega
      exact not_25_dvd_of_isStar_7_18 ha718 hstar hd
  have hS3_ok : ∀ a ∈ S3, ∀ p, p.Prime → p * p ∣ a * b' + 1 → p ≠ 2 ∧ p ≠ 5 := by
    intro a ha p hp hd
    refine ⟨fun h2 => E.not_sq_dvd_of_dvd (h2 ▸ hp) hb'_even (h2 ▸ hd), fun h5 => ?_⟩
    subst h5
    have := Nat.mod_eq_zero_of_dvd hd
    have := hS3_mod2 a ha
    omega
  
  let rs2 : List ℕ :=
    [(Nat.chineseRemainder (by decide : Nat.Coprime 25 4) r₁ r).val % 100,
     (Nat.chineseRemainder (by decide : Nat.Coprime 25 4) r₁ 0).val % 100,
     (Nat.chineseRemainder (by decide : Nat.Coprime 25 4) r₁ 2).val % 100]
  have hS2_mod : ∀ a ∈ S2, a ∈ Icc 1 N ∧ ∃ r0 ∈ rs2, a % 100 = r0 := by
    intro a ha
    have ⟨haI, ⟨har1, ha4⟩, _⟩ := Finset.mem_filter.mp ha
    refine ⟨haI, ?_⟩
    have hcrt_hit : ∀ t < 4, a % 4 = t →
        a % 100 = (Nat.chineseRemainder (by decide : Nat.Coprime 25 4) r₁ t).val % 100 := by
      intro t ht hat
      let hx := Nat.chineseRemainder (by decide : Nat.Coprime 25 4) r₁ t
      have hm25 : a ≡ hx.val [MOD 25] := by
        have h1 : a ≡ r₁ [MOD 25] := by change a % 25 = r₁ % 25; rw [har1, Nat.mod_eq_of_lt (by rcases hr12 with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ <;> omega)]
        exact h1.trans hx.property.1.symm
      have hm4 : a ≡ hx.val [MOD 4] := by
        have h1 : a ≡ t [MOD 4] := by change a % 4 = t % 4; rw [hat, Nat.mod_eq_of_lt ht]
        exact h1.trans hx.property.2.symm
      exact (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 25 4)).mp ⟨hm25, hm4⟩
    rcases ha4 with har | hae
    · exact ⟨_, by simp [rs2], hcrt_hit r (by omega) har⟩
    · have : a % 4 = 0 ∨ a % 4 = 2 := by omega
      rcases this with h0 | h2
      · exact ⟨_, by simp [rs2], hcrt_hit 0 (by decide) h0⟩
      · exact ⟨_, by simp [rs2], hcrt_hit 2 (by decide) h2⟩
  
  suffices hsumR : ((((Icc 1 N).filter (fun a => a % 25 = r₁ ∧ a % 4 = 4 - r)).card : ℕ) : ℝ) +
      (S2.card : ℝ) + (S3.card : ℝ) + (S4.card : ℝ) ≤ (N : ℝ) / 25 - 2 by
    have hN7 : (N : ℝ) / 25 - 2 ≤ (((N - 7) / 25 : ℕ) : ℝ) := by
      have h1 : N - 7 < ((N - 7) / 25) * 25 + 25 := Nat.lt_div_mul_add (by decide)
      have h2 : (N : ℝ) - 7 ≤ (((N - 7) / 25 * 25 + 25 : ℕ) : ℝ) := by
        have hcast : ((N - 7 : ℕ) : ℝ) ≤ (((N - 7) / 25 * 25 + 25 : ℕ) : ℝ) := by exact_mod_cast h1.le
        rw [Nat.cast_sub (by omega)] at hcast; simpa using hcast
      push_cast at h2; linarith
    have hgoalR : ((((Icc 1 N).filter (fun a => a % 25 = r₁ ∧ a % 4 = 4 - r)).card + S2.card + S3.card + S4.card : ℕ) : ℝ) ≤
        (((N - 7) / 25 : ℕ) : ℝ) := by push_cast; linarith
    exact le_trans (by exact_mod_cast hgoalR) hc7
  have hK_bound : ∀ K : ℕ, (K = 40 ∧ N ≤ 40000000 ∨ K = 48 ∧ 40000000 < N) →
      ((((Icc 1 N).filter (fun a => a % 25 = r₁ ∧ a % 4 = 4 - r)).card : ℕ) : ℝ) +
      (S2.card : ℝ) + (S3.card : ℝ) + (S4.card : ℝ) ≤ (N : ℝ) / 25 - 2 := by
    intro K hKspec
    have hKpos : 0 < K := by rcases hKspec with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
    have h32 : 32768 ≤ N / K := by rcases hKspec with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
    have hpi := pi_NK_real E hKpos h32
    have hsp2 := split_by_small_primes E (K := K) hKpos S2
      (fun a ha => ⟨(Finset.mem_filter.mp ha).1, (Finset.mem_filter.mp ha).2.2⟩)
      (fun p => p ≠ 2 ∧ p ≠ 5) hS2_ok
    have hsp3 := split_by_small_primes E (K := K) hKpos S3
      (fun a ha => ⟨(Finset.mem_filter.mp ha).1, (Finset.mem_filter.mp ha).2.2⟩)
      (fun p => p ≠ 2 ∧ p ≠ 5) hS3_ok
    let Q2 := (Nat.primesLE (N / K)).filter (fun p => ¬ p ∣ b ∧ p ≠ 2 ∧ p ≠ 5)
    let S2_lg := S2.filter (fun a => ∀ q, q.Prime → K * q ≤ N → ¬ q * q ∣ a * b + 1)
    let Q3 := (Nat.primesLE (N / K)).filter (fun p => ¬ p ∣ b' ∧ p ≠ 2 ∧ p ≠ 5)
    let S3_lg := S3.filter (fun a => ∀ q, q.Prime → K * q ≤ N → ¬ q * q ∣ a * b' + 1)
    have hQ2_card : (Q2.card : ℝ) ≤ ((Nat.primesLE (N / K)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
    have hQ3_card : (Q3.card : ℝ) ≤ ((Nat.primesLE (N / K)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
    have hQ2_sq := primes_sq_le_card E (N := N) Q2 (fun p hp => (Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1).2)
    have hSL2 := E.large_any_odd (K := K) S2_lg hNlo hNhi hb hb_odd hsp2.2
    have hSL3 := E.large_mod25_even (K := K) S3_lg hNlo hNhi hb' hb'_even hb'_no5 (fun a ha => by
      have ⟨haI, hex, hno⟩ := hsp3.2 a ha
      exact ⟨haI, hS3_mod2 a (Finset.mem_filter.mp ha).1, hex, hno⟩)
    have hQ3_sum : ((∑ p ∈ Q3, (S3.filter (fun a => p * p ∣ a * b' + 1)).card : ℕ) : ℝ) ≤
        (1 / 25 : ℝ) * (N : ℝ) * (1632 / 10000 : ℝ) + (Q3.card : ℝ) := by
      have h := sum_Q_classes_le E (M := 25) (by decide) (by decide) [r₂] (by simp) S3
        (fun a ha => ⟨(Finset.mem_filter.mp ha).1, r₂, by simp, (Finset.mem_filter.mp ha).2.1⟩)
        Q3 (fun p hp => by have ⟨hm, hnb, h2, h5⟩ := Finset.mem_filter.mp hp; exact ⟨(Nat.mem_primesLE.mp hm).2, h2, h5, hnb⟩)
        Q3.card (Finset.card_le_card (Finset.filter_subset _ _))
      simpa using h
    have hS2R : (S2.card : ℝ) ≤ ((∑ p ∈ Q2, (S2.filter (fun a => p * p ∣ a * b + 1)).card : ℕ) : ℝ) + (S2_lg.card : ℝ) := by
      exact_mod_cast hsp2.1
    have hS3R : (S3.card : ℝ) ≤ ((∑ p ∈ Q3, (S3.filter (fun a => p * p ∣ a * b' + 1)).card : ℕ) : ℝ) + (S3_lg.card : ℝ) := by
      exact_mod_cast hsp3.1
    have hV4 := vCount_mod4_le E hNlo hNhi hr
    rcases hKspec with ⟨rfl, hN40⟩ | ⟨rfl, hN40⟩
    · by_cases hN10 : N ≤ 10000000
      · have hQ2_s := sum_Q_classes_le E (M := 100) (by decide) (dvd_refl 100) rs2 (by simp [rs2]) S2 hS2_mod
          Q2 (fun p hp => by have ⟨hm, hnb, h2, h5⟩ := Finset.mem_filter.mp hp; exact ⟨(Nat.mem_primesLE.mp hm).2, h2, h5, hnb⟩)
          446 (hQ2_sq.1 hN10)
        simp only [rs2, List.length_cons, List.length_nil] at hQ2_s
        have hR2 : (S2_lg.card : ℝ) ≤ 8240 := by exact_mod_cast hSL2.1 hN10 rfl
        have hR3 : (S3_lg.card : ℝ) ≤ 8896 := by exact_mod_cast hSL3.1 hN10 rfl
        have hS4R := hV4.1 hN10
        have hNloR : (5000000 : ℝ) < N := by exact_mod_cast hNlo
        norm_num [-Nat.cast_sum] at hQ2_s ⊢
        linarith
      · have hQ2_s := sum_Q_classes_le E (M := 100) (by decide) (dvd_refl 100) rs2 (by simp [rs2]) S2 hS2_mod
          Q2 (fun p hp => by have ⟨hm, hnb, h2, h5⟩ := Finset.mem_filter.mp hp; exact ⟨(Nat.mem_primesLE.mp hm).2, h2, h5, hnb⟩)
          1028 (hQ2_sq.2.1 hN40)
        simp only [rs2, List.length_cons, List.length_nil] at hQ2_s
        have hR2 : (S2_lg.card : ℝ) ≤ 16480 := by exact_mod_cast hSL2.2.1 hN40 rfl
        have hR3 : (S3_lg.card : ℝ) ≤ 17792 := by exact_mod_cast hSL3.2.1 hN40 rfl
        have hS4R := hV4.2.1 hN40
        have hN10R : (10000000 : ℝ) < N := by exact_mod_cast (show 10000000 < N by omega)
        norm_num [-Nat.cast_sum] at hQ2_s ⊢
        linarith
    · have hQ2_s := sum_Q_classes_le E (M := 100) (by decide) (dvd_refl 100) rs2 (by simp [rs2]) S2 hS2_mod
        Q2 (fun p hp => by have ⟨hm, hnb, h2, h5⟩ := Finset.mem_filter.mp hp; exact ⟨(Nat.mem_primesLE.mp hm).2, h2, h5, hnb⟩)
        1900 (hQ2_sq.2.2 hNhi)
      simp only [rs2, List.length_cons, List.length_nil] at hQ2_s
      have hR2 : (S2_lg.card : ℝ) ≤ 46944 := by exact_mod_cast hSL2.2.2 rfl
      have hR3 : (S3_lg.card : ℝ) ≤ 49920 := by exact_mod_cast hSL3.2.2 rfl
      have hS4R := hV4.2.2
      have hN40R : (40000000 : ℝ) < N := by exact_mod_cast hN40
      norm_num [-Nat.cast_sum] at hQ2_s ⊢
      linarith
  by_cases hN40 : N ≤ 40000000
  · exact hK_bound 40 (Or.inl ⟨rfl, hN40⟩)
  · exact hK_bound 48 (Or.inr ⟨rfl, by omega⟩)

private lemma vCount_odd_le (E : VerifiedEngine) {N : ℕ} (hNlo : 5000000 < N) (hNhi : N < 160000000) :
    let S := (Finset.Icc 1 N).filter (fun a => ((a % 25 ≠ 7 ∧ a % 25 ≠ 18) ∧ a % 2 = 1) ∧ ¬ Squarefree (a * a + 1))
    (N ≤ 10000000 → (S.card : ℝ) ≤ (46 / 100 * (273 / 10000) + 1 / 2 * (1 / 792) : ℝ) * (N : ℝ) +
      1746 + 8 * (((N : ℝ) / 120 - 32768) / 60 + 1) + 3744 + 720 + 509) ∧
    (N ≤ 40000000 → (S.card : ℝ) ≤ (46 / 100 * (273 / 10000) + 1 / 2 * (1 / 792) : ℝ) * (N : ℝ) +
      (2 / 15 : ℝ) * ((N : ℝ) / 120) - 1338 + 3744 + 720 + 941) ∧
    ((S.card : ℝ) ≤ (46 / 100 * (273 / 10000) + 1 / 2 * (1 / 792) : ℝ) * (N : ℝ) +
      (2 / 15 : ℝ) * ((N : ℝ) / 120) - 1338 + 3744 + 720 + 1746) := by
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
      have ⟨hm, h4, h13⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hpLe).1
      exact Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨h400, (Nat.mem_primesLE.mp hm).2⟩, h4, h13⟩
    exact (Finset.card_le_card hsub400).trans E.pi4_400
  have hQ400_sum : ((∑ p ∈ Q_400, (S.filter (fun a => p * p ∣ a * a + 1)).card : ℕ) : ℝ) ≤
      (46 / 100 : ℝ) * (273 / 10000 : ℝ) * (N : ℝ) + 720 := by
    rw [Nat.cast_sum]
    have hterm : ∀ p ∈ Q_400, ((S.filter (fun a => p * p ∣ a * a + 1)).card : ℝ) ≤
        (46 / 100 : ℝ) * (N : ℝ) * ((2 : ℝ) / (p : ℝ) ^ 2) + 20 := by
      intro p hp
      have ⟨hpLe, _⟩ := Finset.mem_filter.mp hp
      have ⟨hm, _, h13⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hpLe).1
      have hpr := (Nat.mem_primesLE.mp hm).2
      obtain ⟨r₁, r₂, hroots⟩ := E.diag_two_roots hpr (by omega)
      have hpp : 0 < p * p := Nat.mul_pos hpr.pos hpr.pos
      let F := fun r c => (Finset.Icc 1 N).filter (fun a => (a % 25 ≠ 7 ∧ a % 25 ≠ 18) ∧ a % 4 = r ∧ a % (p * p) = c)
      have hsub1 : S.filter (fun a => p * p ∣ a * a + 1) ⊆
          (F 1 (r₁ % (p * p)) ∪ F 3 (r₁ % (p * p))) ∪ (F 1 (r₂ % (p * p)) ∪ F 3 (r₂ % (p * p))) := by
        intro a ha
        have ⟨haS, hpd⟩ := Finset.mem_filter.mp ha
        have ⟨haI, ⟨hstar, ha2⟩, _⟩ := Finset.mem_filter.mp haS
        have ha4 : a % 4 = 1 ∨ a % 4 = 3 := by omega
        rcases hroots a hpd with h1 | h2
        · apply Finset.mem_union_left
          rcases ha4 with h41 | h43
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨haI, hstar, h41, by rw [h1, Nat.mod_eq_of_lt (h1 ▸ Nat.mod_lt a hpp)]⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨haI, hstar, h43, by rw [h1, Nat.mod_eq_of_lt (h1 ▸ Nat.mod_lt a hpp)]⟩)
        · apply Finset.mem_union_right
          rcases ha4 with h41 | h43
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨haI, hstar, h41, by rw [h2, Nat.mod_eq_of_lt (h2 ▸ Nat.mod_lt a hpp)]⟩)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨haI, hstar, h43, by rw [h2, Nat.mod_eq_of_lt (h2 ▸ Nat.mod_lt a hpp)]⟩)
      have hleU : (S.filter (fun a => p * p ∣ a * a + 1)).card ≤
          (F 1 (r₁ % (p * p))).card + (F 3 (r₁ % (p * p))).card +
          (F 1 (r₂ % (p * p))).card + (F 3 (r₂ % (p * p))).card := by
        have h1 := (Finset.card_le_card hsub1).trans (Finset.card_union_le _ _)
        have h2 := Finset.card_union_le (F 1 (r₁ % (p * p))) (F 3 (r₁ % (p * p)))
        have h3 := Finset.card_union_le (F 1 (r₂ % (p * p))) (F 3 (r₂ % (p * p)))
        omega
      have hleR : ((S.filter (fun a => p * p ∣ a * a + 1)).card : ℝ) ≤
          ((F 1 (r₁ % (p * p))).card : ℝ) + ((F 3 (r₁ % (p * p))).card : ℝ) +
          ((F 1 (r₂ % (p * p))).card : ℝ) + ((F 3 (r₂ % (p * p))).card : ℝ) := by exact_mod_cast hleU
      have hr11 := E.card_IsStar_mod4_psq_le (N := N) (r := 1) hpr h13 (by decide) (Nat.mod_lt r₁ hpp)
      have hr31 := E.card_IsStar_mod4_psq_le (N := N) (r := 3) hpr h13 (by decide) (Nat.mod_lt r₁ hpp)
      have hr12 := E.card_IsStar_mod4_psq_le (N := N) (r := 1) hpr h13 (by decide) (Nat.mod_lt r₂ hpp)
      have hr32 := E.card_IsStar_mod4_psq_le (N := N) (r := 3) hpr h13 (by decide) (Nat.mod_lt r₂ hpp)
      linarith [show 4 * ((23 / 100 : ℝ) * (N : ℝ) / (p : ℝ) ^ 2) = (46 / 100 : ℝ) * (N : ℝ) * ((2 : ℝ) / (p : ℝ) ^ 2) by ring]
    have hsum400 := E.sum_1m4_le400 Q_400 (fun p hp => by
      have ⟨hpLe, h400⟩ := Finset.mem_filter.mp hp
      have ⟨hm, h4, h13⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hpLe).1
      exact ⟨(Nat.mem_primesLE.mp hm).2, h4, h13, h400⟩)
    have hQ400R : (Q_400.card : ℝ) ≤ 36 := by exact_mod_cast hQ400_card
    calc ∑ p ∈ Q_400, ((S.filter (fun a => p * p ∣ a * a + 1)).card : ℝ)
        ≤ ∑ p ∈ Q_400, ((46 / 100 : ℝ) * (N : ℝ) * ((2 : ℝ) / (p : ℝ) ^ 2) + 20) := Finset.sum_le_sum hterm
      _ = (46 / 100 : ℝ) * (N : ℝ) * (∑ p ∈ Q_400, (2 : ℝ) / (p : ℝ) ^ 2) + 20 * (Q_400.card : ℝ) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp [mul_comm]
      _ ≤ (46 / 100 : ℝ) * (273 / 10000 : ℝ) * (N : ℝ) + 720 := by
          have hnn : (0 : ℝ) ≤ (46 / 100 : ℝ) * (N : ℝ) := by positivity
          nlinarith
  have hQmid_sum : ((∑ p ∈ Q_mid, (S.filter (fun a => p * p ∣ a * a + 1)).card : ℕ) : ℝ) ≤
      (1 / 2 : ℝ) * (1 / 792 : ℝ) * (N : ℝ) + 2 * (Q_mid.card : ℝ) := by
    rw [Nat.cast_sum]
    have hterm : ∀ p ∈ Q_mid, ((S.filter (fun a => p * p ∣ a * a + 1)).card : ℝ) ≤
        (1 / 2 : ℝ) * (N : ℝ) * ((2 : ℝ) / (p : ℝ) ^ 2) + 2 := by
      intro p hp
      have ⟨hpLe, _⟩ := Finset.mem_filter.mp hp
      have ⟨hm, _, h13⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hpLe).1
      have hpr := (Nat.mem_primesLE.mp hm).2
      obtain ⟨r₁, r₂, hroots⟩ := E.diag_two_roots hpr (by omega)
      have hcop2 : Nat.Coprime 2 (p * p) := by
        rw [← pow_two]
        exact (Nat.prime_two.coprime_iff_not_dvd.mpr (fun h => by
          rcases hpr.eq_one_or_self_of_dvd 2 h with h1 | h2 <;> omega)).pow_right 2
      have hsub1 : S.filter (fun a => p * p ∣ a * a + 1) ⊆
          ((Finset.Icc 1 N).filter (fun a => a % 2 = 1 ∧ a % (p * p) = r₁)) ∪
          ((Finset.Icc 1 N).filter (fun a => a % 2 = 1 ∧ a % (p * p) = r₂)) := by
        intro a ha
        have ⟨haS, hpd⟩ := Finset.mem_filter.mp ha
        have ⟨haI, ⟨_, ha2⟩, _⟩ := Finset.mem_filter.mp haS
        rcases hroots a hpd with h1 | h2
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨haI, ha2, h1⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨haI, ha2, h2⟩)
      have hleU : (S.filter (fun a => p * p ∣ a * a + 1)).card ≤ 2 * (N / (2 * (p * p)) + 1) := by
        have h1 := (Finset.card_le_card hsub1).trans (Finset.card_union_le _ _)
        have h2 := E.card_Icc_mod_coprime_le (N := N) (r₁ := 1) (r₂ := r₁) hcop2
        have h3 := E.card_Icc_mod_coprime_le (N := N) (r₁ := 1) (r₂ := r₂) hcop2
        omega
      have hleR : ((S.filter (fun a => p * p ∣ a * a + 1)).card : ℝ) ≤ 2 * (((N / (2 * (p * p)) : ℕ) : ℝ) + 1) := by
        exact_mod_cast hleU
      have hdiv := nat_div_le_real N (2 * (p * p)) (Nat.mul_pos (by decide) (Nat.mul_pos hpr.pos hpr.pos))
      have heq : 2 * ((N : ℝ) / ((2 * (p * p) : ℕ) : ℝ)) = (1 / 2 : ℝ) * (N : ℝ) * ((2 : ℝ) / (p : ℝ) ^ 2) := by
        push_cast; ring
      linarith
    have hsum_gt := E.sum_1m4_gt400 Q_mid (fun p hp => by
      have ⟨hpLe, hgt⟩ := Finset.mem_filter.mp hp
      have ⟨hm, h4, _⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hpLe).1
      exact ⟨(Nat.mem_primesLE.mp hm).2, h4, by omega⟩)
    calc ∑ p ∈ Q_mid, ((S.filter (fun a => p * p ∣ a * a + 1)).card : ℝ)
        ≤ ∑ p ∈ Q_mid, ((1 / 2 : ℝ) * (N : ℝ) * ((2 : ℝ) / (p : ℝ) ^ 2) + 2) := Finset.sum_le_sum hterm
      _ = (1 / 2 : ℝ) * (N : ℝ) * (∑ p ∈ Q_mid, (2 : ℝ) / (p : ℝ) ^ 2) + 2 * (Q_mid.card : ℝ) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp [mul_comm]
      _ ≤ (1 / 2 : ℝ) * (1 / 792 : ℝ) * (N : ℝ) + 2 * (Q_mid.card : ℝ) := by
          have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) * (N : ℝ) := by positivity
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

private lemma vCount_even_le (E : VerifiedEngine) {N : ℕ} (hNlo : 5000000 < N) (hNhi : N < 160000000) :
    let S := (Finset.Icc 1 N).filter (fun a => ((a % 25 ≠ 7 ∧ a % 25 ≠ 18) ∧ a % 2 = 0) ∧ ¬ Squarefree (a * a + 1))
    (N ≤ 10000000 → (S.card : ℝ) ≤ (1 / 2 * (286 / 10000) : ℝ) * (N : ℝ) +
      1746 + 8 * (((N : ℝ) / 120 - 32768) / 60 + 1) + 3744 + 509) ∧
    (N ≤ 40000000 → (S.card : ℝ) ≤ (1 / 2 * (286 / 10000) : ℝ) * (N : ℝ) +
      (2 / 15 : ℝ) * ((N : ℝ) / 120) - 1338 + 3744 + 941) ∧
    ((S.card : ℝ) ≤ (1 / 2 * (286 / 10000) : ℝ) * (N : ℝ) +
      (2 / 15 : ℝ) * ((N : ℝ) / 120) - 1338 + 3744 + 1746) := by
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
  have hQ_sum : ∑ p ∈ Q, (S.filter (fun a => p * p ∣ a * a + 1)).card =
      (∑ p ∈ Q_le, (S.filter (fun a => p * p ∣ a * a + 1)).card) +
      (∑ p ∈ Q_hi, (S.filter (fun a => p * p ∣ a * a + 1)).card) :=
    (Finset.sum_filter_add_sum_filter_not Q (fun p => p * p ≤ 2 * N) _).symm
  have hQ_card : Q_le.card + Q_hi.card = Q.card := Finset.card_filter_add_card_filter_not _
  have hQle_sum : ((∑ p ∈ Q_le, (S.filter (fun a => p * p ∣ a * a + 1)).card : ℕ) : ℝ) ≤
      (1 / 2 : ℝ) * (286 / 10000 : ℝ) * (N : ℝ) + 2 * (Q_le.card : ℝ) := by
    rw [Nat.cast_sum]
    have hterm : ∀ p ∈ Q_le, ((S.filter (fun a => p * p ∣ a * a + 1)).card : ℝ) ≤
        (1 / 2 : ℝ) * (N : ℝ) * ((2 : ℝ) / (p : ℝ) ^ 2) + 2 := by
      intro p hp
      have ⟨hm, _, h13⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hp).1
      have hpr := (Nat.mem_primesLE.mp hm).2
      obtain ⟨r₁, r₂, hroots⟩ := E.diag_two_roots hpr (by omega)
      have hcop2 : Nat.Coprime 2 (p * p) := by
        rw [← pow_two]
        exact (Nat.prime_two.coprime_iff_not_dvd.mpr (fun h => by
          rcases hpr.eq_one_or_self_of_dvd 2 h with h1 | h2 <;> omega)).pow_right 2
      have hsub1 : S.filter (fun a => p * p ∣ a * a + 1) ⊆
          ((Finset.Icc 1 N).filter (fun a => a % 2 = 0 ∧ a % (p * p) = r₁)) ∪
          ((Finset.Icc 1 N).filter (fun a => a % 2 = 0 ∧ a % (p * p) = r₂)) := by
        intro a ha
        have ⟨haS, hpd⟩ := Finset.mem_filter.mp ha
        have ⟨haI, ⟨_, ha2⟩, _⟩ := Finset.mem_filter.mp haS
        rcases hroots a hpd with h1 | h2
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨haI, ha2, h1⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨haI, ha2, h2⟩)
      have hleU : (S.filter (fun a => p * p ∣ a * a + 1)).card ≤ 2 * (N / (2 * (p * p)) + 1) := by
        have h1 := (Finset.card_le_card hsub1).trans (Finset.card_union_le _ _)
        have h2 := E.card_Icc_mod_coprime_le (N := N) (r₁ := 0) (r₂ := r₁) hcop2
        have h3 := E.card_Icc_mod_coprime_le (N := N) (r₁ := 0) (r₂ := r₂) hcop2
        omega
      have hleR : ((S.filter (fun a => p * p ∣ a * a + 1)).card : ℝ) ≤ 2 * (((N / (2 * (p * p)) : ℕ) : ℝ) + 1) := by
        exact_mod_cast hleU
      have hdiv := nat_div_le_real N (2 * (p * p)) (Nat.mul_pos (by decide) (Nat.mul_pos hpr.pos hpr.pos))
      have heq : 2 * ((N : ℝ) / ((2 * (p * p) : ℕ) : ℝ)) = (1 / 2 : ℝ) * (N : ℝ) * ((2 : ℝ) / (p : ℝ) ^ 2) := by
        push_cast; ring
      linarith
    have hsum13 := E.sum_1m4_ge13 Q_le (fun p hp => by
      have ⟨hm, h4, h13⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hp).1
      exact ⟨(Nat.mem_primesLE.mp hm).2, h4, h13⟩)
    calc ∑ p ∈ Q_le, ((S.filter (fun a => p * p ∣ a * a + 1)).card : ℝ)
        ≤ ∑ p ∈ Q_le, ((1 / 2 : ℝ) * (N : ℝ) * ((2 : ℝ) / (p : ℝ) ^ 2) + 2) := Finset.sum_le_sum hterm
      _ = (1 / 2 : ℝ) * (N : ℝ) * (∑ p ∈ Q_le, (2 : ℝ) / (p : ℝ) ^ 2) + 2 * (Q_le.card : ℝ) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp [mul_comm]
      _ ≤ (1 / 2 : ℝ) * (286 / 10000 : ℝ) * (N : ℝ) + 2 * (Q_le.card : ℝ) := by
          have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) * (N : ℝ) := by positivity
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
  have hQ4 := primes4_2sq_le_card E (N := N) Q (fun p hp => by
    have ⟨hm, h4, _⟩ := Finset.mem_filter.mp hp; exact ⟨(Nat.mem_primesLE.mp hm).2, h4⟩)
  have hScardR : (S.card : ℝ) ≤
      ((∑ p ∈ Q_le, (S.filter (fun a => p * p ∣ a * a + 1)).card : ℕ) : ℝ) +
      ((∑ p ∈ Q_hi, (S.filter (fun a => p * p ∣ a * a + 1)).card : ℕ) : ℝ) +
      (S_large.card : ℝ) := by
    have : S.card ≤ (∑ p ∈ Q_le, (S.filter (fun a => p * p ∣ a * a + 1)).card) +
        (∑ p ∈ Q_hi, (S.filter (fun a => p * p ∣ a * a + 1)).card) + S_large.card := by omega
    exact_mod_cast this
  have hQhiR : ((∑ p ∈ Q_hi, (S.filter (fun a => p * p ∣ a * a + 1)).card : ℕ) : ℝ) ≤ (Q_hi.card : ℝ) := by
    exact_mod_cast hQhi_sum
  have hSLR : (S_large.card : ℝ) ≤ 3744 := by exact_mod_cast hSL
  have hQcardR : (Q_le.card : ℝ) + (Q_hi.card : ℝ) ≤ (((Nat.primesLE (N / 120)).filter (fun p => p % 4 = 1)).card : ℝ) := by
    exact_mod_cast (hQ_card.le.trans hQ_le_pi4)
  refine ⟨fun h10 => ?_, fun h40 => ?_, ?_⟩
  · have hm : (Q_le.card : ℝ) ≤ 509 := by exact_mod_cast hQ4.1 h10
    linarith
  · have hm : (Q_le.card : ℝ) ≤ 941 := by exact_mod_cast hQ4.2.1 h40
    linarith
  · have hm : (Q_le.card : ℝ) ≤ 1746 := by exact_mod_cast hQ4.2.2 hNhi
    linarith

private lemma mod100_of_mod25_mod4 {a r25 r4 : ℕ} (h25 : r25 < 25) (h4 : r4 < 4)
    (ha25 : a % 25 = r25) (ha4 : a % 4 = r4) :
    a % 100 = (Nat.chineseRemainder (by decide : Nat.Coprime 25 4) r25 r4).val % 100 := by
  let hx := Nat.chineseRemainder (by decide : Nat.Coprime 25 4) r25 r4
  have hm25 : a ≡ hx.val [MOD 25] :=
    (show a ≡ r25 [MOD 25] by change a % 25 = r25 % 25; rw [ha25, Nat.mod_eq_of_lt h25]).trans hx.property.1.symm
  have hm4 : a ≡ hx.val [MOD 4] :=
    (show a ≡ r4 [MOD 4] by change a % 4 = r4 % 4; rw [ha4, Nat.mod_eq_of_lt h4]).trans hx.property.2.symm
  exact (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 25 4)).mp ⟨hm25, hm4⟩

private lemma c7_lower_real (E : VerifiedEngine) {N : ℕ} (hNlo : 5000000 < N) {x : ℕ}
    (hx : (x : ℝ) ≤ (N : ℝ) / 25 - 2) : x ≤ ((Icc 1 N).filter (fun a => a % 25 = 7)).card := by
  have hN7 : (N : ℝ) / 25 - 2 ≤ (((N - 7) / 25 : ℕ) : ℝ) := by
    have h1 : N - 7 < ((N - 7) / 25) * 25 + 25 := Nat.lt_div_mul_add (by decide)
    have h2 : (N : ℝ) - 7 ≤ (((N - 7) / 25 * 25 + 25 : ℕ) : ℝ) := by
      have hcast : ((N - 7 : ℕ) : ℝ) ≤ (((N - 7) / 25 * 25 + 25 : ℕ) : ℝ) := by exact_mod_cast h1.le
      rw [Nat.cast_sub (by omega)] at hcast; simpa using hcast
    push_cast at h2; linarith
  have hle : (x : ℝ) ≤ (((N - 7) / 25 : ℕ) : ℝ) := hx.trans hN7
  exact le_trans (by exact_mod_cast hle) (E.c7_lower N)

private lemma caseIII2a_bound (E : VerifiedEngine) {N b r : ℕ}
    (hNlo : 5000000 < N) (hNhi : N < 160000000)
    (hb : b ∈ Icc 1 N) (hstar : b % 25 ≠ 7 ∧ b % 25 ≠ 18) (hbr : b % 4 = r) (hr : r = 1 ∨ r = 3) :
    ((Icc 1 N).filter (fun a => (a % 25 = 7 ∨ a % 25 = 18) ∧ a % 4 = 4 - r)).card +
    ((Icc 1 N).filter (fun a => ((a % 25 = 7 ∨ a % 25 = 18) ∧ a % 4 = r) ∧ ¬ Squarefree (a * b + 1))).card +
    ((Icc 1 N).filter (fun x => ((x % 25 ≠ 7 ∧ x % 25 ≠ 18) ∧ x % 4 = r) ∧ ¬ Squarefree (x * x + 1))).card ≤
    ((Icc 1 N).filter (fun a => a % 25 = 7)).card := by
  let S1 := (Icc 1 N).filter (fun a => (a % 25 = 7 ∨ a % 25 = 18) ∧ a % 4 = 4 - r)
  let S2 := (Icc 1 N).filter (fun a => ((a % 25 = 7 ∨ a % 25 = 18) ∧ a % 4 = r) ∧ ¬ Squarefree (a * b + 1))
  let S3 := (Icc 1 N).filter (fun x => ((x % 25 ≠ 7 ∧ x % 25 ≠ 18) ∧ x % 4 = r) ∧ ¬ Squarefree (x * x + 1))
  have hT1 : S1.card ≤ 2 * (N / 100 + 1) := by
    have hsub : S1 ⊆ ((Icc 1 N).filter (fun a => a % 25 = 7 ∧ a % 4 = 4 - r)) ∪
        ((Icc 1 N).filter (fun a => a % 25 = 18 ∧ a % 4 = 4 - r)) := by
      intro a ha
      have ⟨haI, hor, ha4⟩ := Finset.mem_filter.mp ha
      rcases hor with h7 | h18
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨haI, h7, ha4⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨haI, h18, ha4⟩)
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h2 := E.card_Icc_mod_coprime_le (N := N) (r₁ := 7) (r₂ := 4 - r) (by decide : Nat.Coprime 25 4)
    have h3 := E.card_Icc_mod_coprime_le (N := N) (r₁ := 18) (r₂ := 4 - r) (by decide : Nat.Coprime 25 4)
    omega
  have hT1R : (S1.card : ℝ) ≤ (N : ℝ) / 50 + 2 := by
    have h1 : (S1.card : ℝ) ≤ 2 * (((N / 100 : ℕ) : ℝ) + 1) := by exact_mod_cast hT1
    linarith [nat_div_le_real N 100 (by decide)]
  have hb_odd : ¬ 2 ∣ b := by omega
  have hS2_ok : ∀ a ∈ S2, ∀ p, p.Prime → p * p ∣ a * b + 1 → p ≠ 2 ∧ p ≠ 5 := by
    intro a ha p _ hd
    have ⟨_, ⟨ha718, har⟩, _⟩ := Finset.mem_filter.mp ha
    refine ⟨fun h2 => ?_, fun h5 => ?_⟩
    · subst h2
      apply not_four_dvd_of_even_or_same_odd (a := a) (b := b) _ hd
      rcases hr with rfl | rfl
      · exact Or.inr (Or.inr (Or.inl ⟨har, hbr⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨har, hbr⟩))
    · subst h5; exact not_25_dvd_of_isStar_7_18 ha718 hstar hd
  let rs2 : List ℕ :=
    [(Nat.chineseRemainder (by decide : Nat.Coprime 25 4) 7 r).val % 100,
     (Nat.chineseRemainder (by decide : Nat.Coprime 25 4) 18 r).val % 100]
  have hS2_mod : ∀ a ∈ S2, a ∈ Icc 1 N ∧ ∃ r0 ∈ rs2, a % 100 = r0 := by
    intro a ha
    have ⟨haI, ⟨ha718, har⟩, _⟩ := Finset.mem_filter.mp ha
    refine ⟨haI, ?_⟩
    rcases ha718 with h7 | h18
    · exact ⟨_, by simp [rs2], mod100_of_mod25_mod4 (by decide) (by omega) h7 har⟩
    · exact ⟨_, by simp [rs2], mod100_of_mod25_mod4 (by decide) (by omega) h18 har⟩
  apply c7_lower_real E hNlo
  suffices hsumR : (S1.card : ℝ) + (S2.card : ℝ) + (S3.card : ℝ) ≤ (N : ℝ) / 25 - 2 by
    push_cast; exact hsumR
  have hK_bound : ∀ K : ℕ, (K = 40 ∧ N ≤ 40000000 ∨ K = 48 ∧ 40000000 < N) →
      (S1.card : ℝ) + (S2.card : ℝ) + (S3.card : ℝ) ≤ (N : ℝ) / 25 - 2 := by
    intro K hKspec
    have hKpos : 0 < K := by rcases hKspec with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
    have h32 : 32768 ≤ N / K := by rcases hKspec with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
    have hpi := pi_NK_real E hKpos h32
    have hsp2 := split_by_small_primes E (K := K) hKpos S2
      (fun a ha => ⟨(Finset.mem_filter.mp ha).1, (Finset.mem_filter.mp ha).2.2⟩)
      (fun p => p ≠ 2 ∧ p ≠ 5) hS2_ok
    let Q2 := (Nat.primesLE (N / K)).filter (fun p => ¬ p ∣ b ∧ p ≠ 2 ∧ p ≠ 5)
    let S2_lg := S2.filter (fun a => ∀ q, q.Prime → K * q ≤ N → ¬ q * q ∣ a * b + 1)
    have hQ2_card : (Q2.card : ℝ) ≤ ((Nat.primesLE (N / K)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
    have hQ2_sq := primes_sq_le_card E (N := N) Q2 (fun p hp => (Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1).2)
    have hSL2 := E.large_any_odd (K := K) S2_lg hNlo hNhi hb hb_odd hsp2.2
    have hS2R : (S2.card : ℝ) ≤ ((∑ p ∈ Q2, (S2.filter (fun a => p * p ∣ a * b + 1)).card : ℕ) : ℝ) + (S2_lg.card : ℝ) := by
      exact_mod_cast hsp2.1
    have hV4 := vCount_mod4_le E hNlo hNhi hr
    rcases hKspec with ⟨rfl, hN40⟩ | ⟨rfl, hN40⟩
    · by_cases hN10 : N ≤ 10000000
      · have hQ2_s := sum_Q_classes_le E (M := 100) (by decide) (dvd_refl 100) rs2 (by simp [rs2]) S2 hS2_mod
          Q2 (fun p hp => by have ⟨hm, hnb, h2, h5⟩ := Finset.mem_filter.mp hp; exact ⟨(Nat.mem_primesLE.mp hm).2, h2, h5, hnb⟩)
          446 (hQ2_sq.1 hN10)
        simp only [rs2, List.length_cons, List.length_nil] at hQ2_s
        have hR2 : (S2_lg.card : ℝ) ≤ 8240 := by exact_mod_cast hSL2.1 hN10 rfl
        have hS3R := hV4.1 hN10
        have hNloR : (5000000 : ℝ) < N := by exact_mod_cast hNlo
        norm_num [-Nat.cast_sum] at hQ2_s ⊢; linarith
      · have hQ2_s := sum_Q_classes_le E (M := 100) (by decide) (dvd_refl 100) rs2 (by simp [rs2]) S2 hS2_mod
          Q2 (fun p hp => by have ⟨hm, hnb, h2, h5⟩ := Finset.mem_filter.mp hp; exact ⟨(Nat.mem_primesLE.mp hm).2, h2, h5, hnb⟩)
          1028 (hQ2_sq.2.1 hN40)
        simp only [rs2, List.length_cons, List.length_nil] at hQ2_s
        have hR2 : (S2_lg.card : ℝ) ≤ 16480 := by exact_mod_cast hSL2.2.1 hN40 rfl
        have hS3R := hV4.2.1 hN40
        have hN10R : (10000000 : ℝ) < N := by exact_mod_cast (show 10000000 < N by omega)
        norm_num [-Nat.cast_sum] at hQ2_s ⊢; linarith
    · have hQ2_s := sum_Q_classes_le E (M := 100) (by decide) (dvd_refl 100) rs2 (by simp [rs2]) S2 hS2_mod
        Q2 (fun p hp => by have ⟨hm, hnb, h2, h5⟩ := Finset.mem_filter.mp hp; exact ⟨(Nat.mem_primesLE.mp hm).2, h2, h5, hnb⟩)
        1900 (hQ2_sq.2.2 hNhi)
      simp only [rs2, List.length_cons, List.length_nil] at hQ2_s
      have hR2 : (S2_lg.card : ℝ) ≤ 46944 := by exact_mod_cast hSL2.2.2 rfl
      have hS3R := hV4.2.2
      have hN40R : (40000000 : ℝ) < N := by exact_mod_cast hN40
      norm_num [-Nat.cast_sum] at hQ2_s ⊢; linarith
  by_cases hN40 : N ≤ 40000000
  · exact hK_bound 40 (Or.inl ⟨rfl, hN40⟩)
  · exact hK_bound 48 (Or.inr ⟨rfl, by omega⟩)

private lemma caseIII1_bound (E : VerifiedEngine) {N b₁ b₃ : ℕ}
    (hNlo : 5000000 < N) (hNhi : N < 160000000)
    (hb₁ : b₁ ∈ Icc 1 N) (hstar₁ : b₁ % 25 ≠ 7 ∧ b₁ % 25 ≠ 18) (hmod₁ : b₁ % 4 = 1)
    (hb₃ : b₃ ∈ Icc 1 N) (hstar₃ : b₃ % 25 ≠ 7 ∧ b₃ % 25 ≠ 18) (hmod₃ : b₃ % 4 = 3) :
    ((Icc 1 N).filter (fun a => ((a % 25 = 7 ∨ a % 25 = 18) ∧ (a % 4 = 1 ∨ a % 2 = 0)) ∧ ¬ Squarefree (a * b₁ + 1))).card +
    ((Icc 1 N).filter (fun a => ((a % 25 = 7 ∨ a % 25 = 18) ∧ a % 4 = 3) ∧ ¬ Squarefree (a * b₃ + 1))).card +
    ((Icc 1 N).filter (fun x => ((x % 25 ≠ 7 ∧ x % 25 ≠ 18) ∧ x % 2 = 1) ∧ ¬ Squarefree (x * x + 1))).card ≤
    ((Icc 1 N).filter (fun a => a % 25 = 7)).card := by
  let S1 := (Icc 1 N).filter (fun a => ((a % 25 = 7 ∨ a % 25 = 18) ∧ (a % 4 = 1 ∨ a % 2 = 0)) ∧ ¬ Squarefree (a * b₁ + 1))
  let S2 := (Icc 1 N).filter (fun a => ((a % 25 = 7 ∨ a % 25 = 18) ∧ a % 4 = 3) ∧ ¬ Squarefree (a * b₃ + 1))
  let S3 := (Icc 1 N).filter (fun x => ((x % 25 ≠ 7 ∧ x % 25 ≠ 18) ∧ x % 2 = 1) ∧ ¬ Squarefree (x * x + 1))
  have hb₁_odd : ¬ 2 ∣ b₁ := by omega
  have hb₃_odd : ¬ 2 ∣ b₃ := by omega
  have hS1_ok : ∀ a ∈ S1, ∀ p, p.Prime → p * p ∣ a * b₁ + 1 → p ≠ 2 ∧ p ≠ 5 := by
    intro a ha p _ hd
    have ⟨_, ⟨ha718, ha4⟩, _⟩ := Finset.mem_filter.mp ha
    refine ⟨fun h2 => ?_, fun h5 => ?_⟩
    · subst h2
      apply not_four_dvd_of_even_or_same_odd (a := a) (b := b₁) _ hd
      rcases ha4 with h1 | he
      · exact Or.inr (Or.inr (Or.inl ⟨h1, hmod₁⟩))
      · exact Or.inr (Or.inl he)
    · subst h5; exact not_25_dvd_of_isStar_7_18 ha718 hstar₁ hd
  have hS2_ok : ∀ a ∈ S2, ∀ p, p.Prime → p * p ∣ a * b₃ + 1 → p ≠ 2 ∧ p ≠ 5 := by
    intro a ha p _ hd
    have ⟨_, ⟨ha718, ha3⟩, _⟩ := Finset.mem_filter.mp ha
    refine ⟨fun h2 => ?_, fun h5 => ?_⟩
    · subst h2
      exact not_four_dvd_of_even_or_same_odd (a := a) (b := b₃) (Or.inr (Or.inr (Or.inr ⟨ha3, hmod₃⟩))) hd
    · subst h5; exact not_25_dvd_of_isStar_7_18 ha718 hstar₃ hd
  let crt := fun r25 r4 => (Nat.chineseRemainder (by decide : Nat.Coprime 25 4) r25 r4).val % 100
  let rs1 : List ℕ := [crt 7 1, crt 7 0, crt 7 2, crt 18 1, crt 18 0, crt 18 2]
  let rs2 : List ℕ := [crt 7 3, crt 18 3]
  have hS1_mod : ∀ a ∈ S1, a ∈ Icc 1 N ∧ ∃ r0 ∈ rs1, a % 100 = r0 := by
    intro a ha
    have ⟨haI, ⟨ha718, ha4⟩, _⟩ := Finset.mem_filter.mp ha
    refine ⟨haI, ?_⟩
    have ha4' : a % 4 = 1 ∨ a % 4 = 0 ∨ a % 4 = 2 := by omega
    rcases ha718 with h7 | h18
    · rcases ha4' with h1 | h0 | h2
      · exact ⟨_, by simp [rs1, crt], mod100_of_mod25_mod4 (by decide) (by decide) h7 h1⟩
      · exact ⟨_, by simp [rs1, crt], mod100_of_mod25_mod4 (by decide) (by decide) h7 h0⟩
      · exact ⟨_, by simp [rs1, crt], mod100_of_mod25_mod4 (by decide) (by decide) h7 h2⟩
    · rcases ha4' with h1 | h0 | h2
      · exact ⟨_, by simp [rs1, crt], mod100_of_mod25_mod4 (by decide) (by decide) h18 h1⟩
      · exact ⟨_, by simp [rs1, crt], mod100_of_mod25_mod4 (by decide) (by decide) h18 h0⟩
      · exact ⟨_, by simp [rs1, crt], mod100_of_mod25_mod4 (by decide) (by decide) h18 h2⟩
  have hS2_mod : ∀ a ∈ S2, a ∈ Icc 1 N ∧ ∃ r0 ∈ rs2, a % 100 = r0 := by
    intro a ha
    have ⟨haI, ⟨ha718, ha3⟩, _⟩ := Finset.mem_filter.mp ha
    refine ⟨haI, ?_⟩
    rcases ha718 with h7 | h18
    · exact ⟨_, by simp [rs2, crt], mod100_of_mod25_mod4 (by decide) (by decide) h7 ha3⟩
    · exact ⟨_, by simp [rs2, crt], mod100_of_mod25_mod4 (by decide) (by decide) h18 ha3⟩
  apply c7_lower_real E hNlo
  suffices hsumR : (S1.card : ℝ) + (S2.card : ℝ) + (S3.card : ℝ) ≤ (N : ℝ) / 25 - 2 by
    push_cast; exact hsumR
  have hK_bound : ∀ K : ℕ, (K = 40 ∧ N ≤ 40000000 ∨ K = 48 ∧ 40000000 < N) →
      (S1.card : ℝ) + (S2.card : ℝ) + (S3.card : ℝ) ≤ (N : ℝ) / 25 - 2 := by
    intro K hKspec
    have hKpos : 0 < K := by rcases hKspec with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
    have h32 : 32768 ≤ N / K := by rcases hKspec with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
    have hpi := pi_NK_real E hKpos h32
    have hsp1 := split_by_small_primes E (K := K) hKpos S1
      (fun a ha => ⟨(Finset.mem_filter.mp ha).1, (Finset.mem_filter.mp ha).2.2⟩)
      (fun p => p ≠ 2 ∧ p ≠ 5) hS1_ok
    have hsp2 := split_by_small_primes E (K := K) hKpos S2
      (fun a ha => ⟨(Finset.mem_filter.mp ha).1, (Finset.mem_filter.mp ha).2.2⟩)
      (fun p => p ≠ 2 ∧ p ≠ 5) hS2_ok
    let Q1 := (Nat.primesLE (N / K)).filter (fun p => ¬ p ∣ b₁ ∧ p ≠ 2 ∧ p ≠ 5)
    let S1_lg := S1.filter (fun a => ∀ q, q.Prime → K * q ≤ N → ¬ q * q ∣ a * b₁ + 1)
    let Q2 := (Nat.primesLE (N / K)).filter (fun p => ¬ p ∣ b₃ ∧ p ≠ 2 ∧ p ≠ 5)
    let S2_lg := S2.filter (fun a => ∀ q, q.Prime → K * q ≤ N → ¬ q * q ∣ a * b₃ + 1)
    have hQ1_card : (Q1.card : ℝ) ≤ ((Nat.primesLE (N / K)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
    have hQ2_card : (Q2.card : ℝ) ≤ ((Nat.primesLE (N / K)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
    have hQ1_sq := primes_sq_le_card E (N := N) Q1 (fun p hp => (Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1).2)
    have hQ2_sq := primes_sq_le_card E (N := N) Q2 (fun p hp => (Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1).2)
    have hSL1 := E.large_any_odd (K := K) S1_lg hNlo hNhi hb₁ hb₁_odd hsp1.2
    have hSL2 := E.large_any_odd (K := K) S2_lg hNlo hNhi hb₃ hb₃_odd hsp2.2
    have hS1R : (S1.card : ℝ) ≤ ((∑ p ∈ Q1, (S1.filter (fun a => p * p ∣ a * b₁ + 1)).card : ℕ) : ℝ) + (S1_lg.card : ℝ) := by
      exact_mod_cast hsp1.1
    have hS2R : (S2.card : ℝ) ≤ ((∑ p ∈ Q2, (S2.filter (fun a => p * p ∣ a * b₃ + 1)).card : ℕ) : ℝ) + (S2_lg.card : ℝ) := by
      exact_mod_cast hsp2.1
    have hVodd := vCount_odd_le E hNlo hNhi
    rcases hKspec with ⟨rfl, hN40⟩ | ⟨rfl, hN40⟩
    · by_cases hN10 : N ≤ 10000000
      · have hQ1_s := sum_Q_classes_le E (M := 100) (by decide) (dvd_refl 100) rs1 (by simp [rs1]) S1 hS1_mod
          Q1 (fun p hp => by have ⟨hm, hnb, h2, h5⟩ := Finset.mem_filter.mp hp; exact ⟨(Nat.mem_primesLE.mp hm).2, h2, h5, hnb⟩)
          446 (hQ1_sq.1 hN10)
        have hQ2_s := sum_Q_classes_le E (M := 100) (by decide) (dvd_refl 100) rs2 (by simp [rs2]) S2 hS2_mod
          Q2 (fun p hp => by have ⟨hm, hnb, h2, h5⟩ := Finset.mem_filter.mp hp; exact ⟨(Nat.mem_primesLE.mp hm).2, h2, h5, hnb⟩)
          446 (hQ2_sq.1 hN10)
        simp only [rs1, rs2, List.length_cons, List.length_nil] at hQ1_s hQ2_s
        have hR1 : (S1_lg.card : ℝ) ≤ 8240 := by exact_mod_cast hSL1.1 hN10 rfl
        have hR2 : (S2_lg.card : ℝ) ≤ 8240 := by exact_mod_cast hSL2.1 hN10 rfl
        have hS3R := hVodd.1 hN10
        have hNloR : (5000000 : ℝ) < N := by exact_mod_cast hNlo
        norm_num [-Nat.cast_sum] at hQ1_s hQ2_s ⊢; linarith
      · have hQ1_s := sum_Q_classes_le E (M := 100) (by decide) (dvd_refl 100) rs1 (by simp [rs1]) S1 hS1_mod
          Q1 (fun p hp => by have ⟨hm, hnb, h2, h5⟩ := Finset.mem_filter.mp hp; exact ⟨(Nat.mem_primesLE.mp hm).2, h2, h5, hnb⟩)
          1028 (hQ1_sq.2.1 hN40)
        have hQ2_s := sum_Q_classes_le E (M := 100) (by decide) (dvd_refl 100) rs2 (by simp [rs2]) S2 hS2_mod
          Q2 (fun p hp => by have ⟨hm, hnb, h2, h5⟩ := Finset.mem_filter.mp hp; exact ⟨(Nat.mem_primesLE.mp hm).2, h2, h5, hnb⟩)
          1028 (hQ2_sq.2.1 hN40)
        simp only [rs1, rs2, List.length_cons, List.length_nil] at hQ1_s hQ2_s
        have hR1 : (S1_lg.card : ℝ) ≤ 16480 := by exact_mod_cast hSL1.2.1 hN40 rfl
        have hR2 : (S2_lg.card : ℝ) ≤ 16480 := by exact_mod_cast hSL2.2.1 hN40 rfl
        have hS3R := hVodd.2.1 hN40
        have hN10R : (10000000 : ℝ) < N := by exact_mod_cast (show 10000000 < N by omega)
        norm_num [-Nat.cast_sum] at hQ1_s hQ2_s ⊢; linarith
    · have hQ1_s := sum_Q_classes_le E (M := 100) (by decide) (dvd_refl 100) rs1 (by simp [rs1]) S1 hS1_mod
        Q1 (fun p hp => by have ⟨hm, hnb, h2, h5⟩ := Finset.mem_filter.mp hp; exact ⟨(Nat.mem_primesLE.mp hm).2, h2, h5, hnb⟩)
        1900 (hQ1_sq.2.2 hNhi)
      have hQ2_s := sum_Q_classes_le E (M := 100) (by decide) (dvd_refl 100) rs2 (by simp [rs2]) S2 hS2_mod
        Q2 (fun p hp => by have ⟨hm, hnb, h2, h5⟩ := Finset.mem_filter.mp hp; exact ⟨(Nat.mem_primesLE.mp hm).2, h2, h5, hnb⟩)
        1900 (hQ2_sq.2.2 hNhi)
      simp only [rs1, rs2, List.length_cons, List.length_nil] at hQ1_s hQ2_s
      have hR1 : (S1_lg.card : ℝ) ≤ 46944 := by exact_mod_cast hSL1.2.2 rfl
      have hR2 : (S2_lg.card : ℝ) ≤ 46944 := by exact_mod_cast hSL2.2.2 rfl
      have hS3R := hVodd.2.2
      have hN40R : (40000000 : ℝ) < N := by exact_mod_cast hN40
      norm_num [-Nat.cast_sum] at hQ1_s hQ2_s ⊢; linarith
  by_cases hN40 : N ≤ 40000000
  · exact hK_bound 40 (Or.inl ⟨rfl, hN40⟩)
  · exact hK_bound 48 (Or.inr ⟨rfl, by omega⟩)

private lemma caseII_bound (E : VerifiedEngine) {N b : ℕ}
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

private lemma vCount_ge37_le (E : VerifiedEngine) {N : ℕ} (hNlo : 5000000 < N) (hNhi : N < 160000000) :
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

private lemma caseII_prime_split_le (E : VerifiedEngine) {N b p pi_sq : ℕ}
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

private lemma caseII_all_bound (E : VerifiedEngine) {N b : ℕ}
    (hNlo : 5000000 < N) (hNhi : N < 160000000)
    (hb : b ∈ Icc 1 N) (hstar : b % 25 ≠ 7 ∧ b % 25 ≠ 18) (hbe : b % 2 = 0) :
    ((Icc 1 N).filter (fun a => (a % 25 = 7 ∨ a % 25 = 18) ∧ ¬ Squarefree (a * b + 1))).card +
    ((Icc 1 N).filter (fun a => (a % 25 ≠ 7 ∧ a % 25 ≠ 18) ∧ ¬ Squarefree (a * b + 1) ∧ ¬ Squarefree (a * a + 1))).card ≤
    ((Icc 1 N).filter (fun a => a % 25 = 7)).card := by
  let S1 := (Icc 1 N).filter (fun a => (a % 25 = 7 ∨ a % 25 = 18) ∧ ¬ Squarefree (a * b + 1))
  let S2 := (Icc 1 N).filter (fun a => (a % 25 ≠ 7 ∧ a % 25 ≠ 18) ∧ ¬ Squarefree (a * b + 1) ∧ ¬ Squarefree (a * a + 1))
  let S13 := S2.filter (fun a => 169 ∣ a * a + 1)
  let S17 := (S2.filter (fun a => ¬ 169 ∣ a * a + 1)).filter (fun a => 289 ∣ a * a + 1)
  let S29 := ((S2.filter (fun a => ¬ 169 ∣ a * a + 1)).filter (fun a => ¬ 289 ∣ a * a + 1)).filter (fun a => 841 ∣ a * a + 1)
  let S_rest := (Icc 1 N).filter (fun a => (a % 25 ≠ 7 ∧ a % 25 ≠ 18) ∧
    ¬ 169 ∣ a * a + 1 ∧ ¬ 289 ∣ a * a + 1 ∧ ¬ 841 ∣ a * a + 1 ∧ ¬ Squarefree (a * a + 1))
  have hS2_sub : S2 ⊆ ((S13 ∪ S17) ∪ S29) ∪ S_rest := fun a ha => by
    have ⟨haI, hst, _, hns⟩ := Finset.mem_filter.mp ha
    by_cases h13 : 169 ∣ a * a + 1
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ha, h13⟩)))
    · by_cases h17 : 289 ∣ a * a + 1
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨ha, h13⟩, h17⟩)))
      · by_cases h29 : 841 ∣ a * a + 1
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨ha, h13⟩, h17⟩, h29⟩))
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨haI, hst, h13, h17, h29, hns⟩)
  let S13_hit := S13.filter (fun a => 169 ∣ a * b + 1)
  let S13_miss := S13.filter (fun a => ¬ 169 ∣ a * b + 1)
  let S17_hit := S17.filter (fun a => 289 ∣ a * b + 1)
  let S17_miss := S17.filter (fun a => ¬ 289 ∣ a * b + 1)
  let S29_hit := S29.filter (fun a => 841 ∣ a * b + 1)
  let S29_miss := S29.filter (fun a => ¬ 841 ∣ a * b + 1)
  let S_tot := ((S1 ∪ S13_miss) ∪ S17_miss) ∪ S29_miss
  have hS12_le : S1.card + S2.card ≤ S_tot.card + S13_hit.card + S17_hit.card + S29_hit.card + S_rest.card := by
    have h13 : S13.card = S13_hit.card + S13_miss.card := (Finset.card_filter_add_card_filter_not _).symm
    have h17 : S17.card = S17_hit.card + S17_miss.card := (Finset.card_filter_add_card_filter_not _).symm
    have h29 : S29.card = S29_hit.card + S29_miss.card := (Finset.card_filter_add_card_filter_not _).symm
    have hd1 : Disjoint S1 S13_miss := Finset.disjoint_left.mpr fun a ha1 ha2 => by
      have h718 := (Finset.mem_filter.mp ha1).2.1
      have hst := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha2).1).1).2.1
      rcases h718 with h7 | h18
      · exact hst.1 h7
      · exact hst.2 h18
    have hd2 : Disjoint (S1 ∪ S13_miss) S17_miss := Finset.disjoint_left.mpr fun a ha1 ha2 => by
      have ha17 := (Finset.mem_filter.mp ha2).1
      have hno13 := (Finset.mem_filter.mp (Finset.mem_filter.mp ha17).1).2
      have hst := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha17).1).1).2.1
      rcases Finset.mem_union.mp ha1 with h1 | h13
      · rcases (Finset.mem_filter.mp h1).2.1 with h7 | h18
        · exact hst.1 h7
        · exact hst.2 h18
      · exact hno13 (Finset.mem_filter.mp (Finset.mem_filter.mp h13).1).2
    have hd3 : Disjoint ((S1 ∪ S13_miss) ∪ S17_miss) S29_miss := Finset.disjoint_left.mpr fun a ha1 ha2 => by
      have ha29 := (Finset.mem_filter.mp ha2).1
      have hno17 := (Finset.mem_filter.mp (Finset.mem_filter.mp ha29).1).2
      have hno13 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha29).1).1).2
      have hst := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ha29).1).1).1).2.1
      rcases Finset.mem_union.mp ha1 with h12 | h17
      · rcases Finset.mem_union.mp h12 with h1 | h13
        · rcases (Finset.mem_filter.mp h1).2.1 with h7 | h18
          · exact hst.1 h7
          · exact hst.2 h18
        · exact hno13 (Finset.mem_filter.mp (Finset.mem_filter.mp h13).1).2
      · exact hno17 (Finset.mem_filter.mp (Finset.mem_filter.mp h17).1).2
    have htot_eq : S_tot.card = S1.card + S13_miss.card + S17_miss.card + S29_miss.card := by
      simp only [S_tot, Finset.card_union_of_disjoint hd3, Finset.card_union_of_disjoint hd2,
        Finset.card_union_of_disjoint hd1]
    have hS2c : S2.card ≤ S13.card + S17.card + S29.card + S_rest.card := by
      have h1 := (Finset.card_le_card hS2_sub).trans (Finset.card_union_le _ _)
      have h2 := Finset.card_union_le (S13 ∪ S17) S29
      have h3 := Finset.card_union_le S13 S17
      omega
    omega
  have hb_even : 2 ∣ b := Nat.dvd_of_mod_eq_zero hbe
  have hS1_mod : ∀ a ∈ S1, a ∈ Icc 1 N ∧ ∃ r0 ∈ ([7, 18] : List ℕ), a % 25 = r0 := fun a ha => by
    have ⟨haI, ha718, _⟩ := Finset.mem_filter.mp ha
    refine ⟨haI, ?_⟩
    rcases ha718 with h7 | h18
    · exact ⟨7, by simp, h7⟩
    · exact ⟨18, by simp, h18⟩
  have hS1_no5 : ∀ a ∈ S1, ¬ 25 ∣ a * b + 1 := fun a ha h25 =>
    not_25_dvd_of_isStar_7_18 (Finset.mem_filter.mp ha).2.1 hstar h25
  apply c7_lower_real E hNlo
  suffices hsumR : (S_tot.card : ℝ) + (S13_hit.card : ℝ) + (S17_hit.card : ℝ) + (S29_hit.card : ℝ) + (S_rest.card : ℝ) ≤
      (N : ℝ) / 25 - 2 by
    have hle : ((S1.card + S2.card : ℕ) : ℝ) ≤
        (S_tot.card : ℝ) + (S13_hit.card : ℝ) + (S17_hit.card : ℝ) + (S29_hit.card : ℝ) + (S_rest.card : ℝ) := by
      exact_mod_cast hS12_le
    exact hle.trans hsumR
  have hK_bound : ∀ K : ℕ, (K = 40 ∧ N ≤ 40000000 ∨ K = 48 ∧ 40000000 < N) →
      (S_tot.card : ℝ) + (S13_hit.card : ℝ) + (S17_hit.card : ℝ) + (S29_hit.card : ℝ) + (S_rest.card : ℝ) ≤
      (N : ℝ) / 25 - 2 := by
    intro K hKspec
    have hKpos : 0 < K := by rcases hKspec with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
    have h32 : 32768 ≤ N / K := by rcases hKspec with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega
    have hpi := pi_NK_real E hKpos h32
    have hStot_mem : ∀ a ∈ S_tot, a ∈ Icc 1 N ∧ ¬ Squarefree (a * b + 1) := fun a ha => by
      rcases Finset.mem_union.mp ha with h12 | h29
      · rcases Finset.mem_union.mp h12 with h1 | h17
        · rcases Finset.mem_union.mp h1 with ha1 | h13
          · exact ⟨(Finset.mem_filter.mp ha1).1, (Finset.mem_filter.mp ha1).2.2⟩
          · have ha2 := (Finset.mem_filter.mp (Finset.mem_filter.mp h13).1).1
            exact ⟨(Finset.mem_filter.mp ha2).1, (Finset.mem_filter.mp ha2).2.2.1⟩
        · have ha2 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h17).1).1).1
          exact ⟨(Finset.mem_filter.mp ha2).1, (Finset.mem_filter.mp ha2).2.2.1⟩
      · have ha2 := (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp h29).1).1).1).1
        exact ⟨(Finset.mem_filter.mp ha2).1, (Finset.mem_filter.mp ha2).2.2.1⟩
    let Q := (Nat.primesLE (N / K)).filter (fun p => ¬ p ∣ b ∧ p ≠ 2 ∧ p ≠ 5)
    let Q_sm := Q.filter (fun p => p * p ≤ N)
    let Q_lg := Q.filter (fun p => ¬ p * p ≤ N)
    let S_lg := S_tot.filter (fun a => ∀ q, q.Prime → K * q ≤ N → ¬ q * q ∣ a * b + 1)
    have hsub_tot : S_tot ⊆ (S_tot.filter (fun a => 25 ∣ a * b + 1)) ∪
        (Q_sm.biUnion (fun q => S_tot.filter (fun a => q * q ∣ a * b + 1))) ∪
        (Q_lg.biUnion (fun q => S_tot.filter (fun a => q * q ∣ a * b + 1))) ∪ S_lg := by
      intro a ha
      by_cases hsm : ∃ q, q.Prime ∧ K * q ≤ N ∧ q * q ∣ a * b + 1
      · obtain ⟨q, hq, hKq, hqd⟩ := hsm
        have hq2 : q ≠ 2 := fun h => E.not_sq_dvd_of_dvd (h ▸ hq) hb_even (h ▸ hqd)
        have hqnb : ¬ q ∣ b := fun h => E.not_sq_dvd_of_dvd hq h hqd
        by_cases hq5 : q = 5
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨ha, by subst hq5; exact hqd⟩)))
        · have hqQ : q ∈ Q := Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr
            ⟨(Nat.le_div_iff_mul_le hKpos).mpr (by rw [mul_comm]; exact hKq), hq⟩, hqnb, hq2, hq5⟩
          by_cases hsq : q * q ≤ N
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_biUnion.mpr ⟨q, Finset.mem_filter.mpr ⟨hqQ, hsq⟩, Finset.mem_filter.mpr ⟨ha, hqd⟩⟩)))
          · exact Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_biUnion.mpr ⟨q, Finset.mem_filter.mpr ⟨hqQ, hsq⟩, Finset.mem_filter.mpr ⟨ha, hqd⟩⟩))
      · push Not at hsm
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ha, hsm⟩)
    
    have h5_tot : (S_tot.filter (fun a => 25 ∣ a * b + 1)).card ≤
        (S13_miss.filter (fun a => 25 ∣ a * b + 1)).card +
        (S17_miss.filter (fun a => 25 ∣ a * b + 1)).card +
        (S29_miss.filter (fun a => 25 ∣ a * b + 1)).card := by
      have hs : S_tot.filter (fun a => 25 ∣ a * b + 1) ⊆
          ((S13_miss.filter (fun a => 25 ∣ a * b + 1)) ∪ (S17_miss.filter (fun a => 25 ∣ a * b + 1))) ∪
          (S29_miss.filter (fun a => 25 ∣ a * b + 1)) := fun a ha => by
        have ⟨haT, h25⟩ := Finset.mem_filter.mp ha
        rcases Finset.mem_union.mp haT with h12 | h29
        · rcases Finset.mem_union.mp h12 with h1 | h17
          · rcases Finset.mem_union.mp h1 with ha1 | h13
            · exact absurd h25 (hS1_no5 a ha1)
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨h13, h25⟩))
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h17, h25⟩))
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h29, h25⟩)
      have h1 := (Finset.card_le_card hs).trans (Finset.card_union_le _ _)
      have h2 := Finset.card_union_le (S13_miss.filter (fun a => 25 ∣ a * b + 1)) (S17_miss.filter (fun a => 25 ∣ a * b + 1))
      omega
    
    have hQsm_tot : ∑ q ∈ Q_sm, (S_tot.filter (fun a => q * q ∣ a * b + 1)).card ≤
        (∑ q ∈ Q_sm, (S1.filter (fun a => q * q ∣ a * b + 1)).card) +
        (∑ q ∈ Q_sm, (S13_miss.filter (fun a => q * q ∣ a * b + 1)).card) +
        (∑ q ∈ Q_sm, (S17_miss.filter (fun a => q * q ∣ a * b + 1)).card) +
        (∑ q ∈ Q_sm, (S29_miss.filter (fun a => q * q ∣ a * b + 1)).card) := by
      simp only [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro q _
      have hs : S_tot.filter (fun a => q * q ∣ a * b + 1) ⊆
          (((S1.filter (fun a => q * q ∣ a * b + 1)) ∪ (S13_miss.filter (fun a => q * q ∣ a * b + 1))) ∪
            (S17_miss.filter (fun a => q * q ∣ a * b + 1))) ∪ (S29_miss.filter (fun a => q * q ∣ a * b + 1)) := fun a ha => by
        have ⟨haT, hqd⟩ := Finset.mem_filter.mp ha
        rcases Finset.mem_union.mp haT with h12 | h29
        · rcases Finset.mem_union.mp h12 with h1 | h17
          · rcases Finset.mem_union.mp h1 with ha1 | h13
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ha1, hqd⟩)))
            · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h13, hqd⟩)))
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h17, hqd⟩))
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨h29, hqd⟩)
      have h1 := (Finset.card_le_card hs).trans (Finset.card_union_le _ _)
      have h2 := Finset.card_union_le ((S1.filter (fun a => q * q ∣ a * b + 1)) ∪ (S13_miss.filter (fun a => q * q ∣ a * b + 1)))
        (S17_miss.filter (fun a => q * q ∣ a * b + 1))
      have h3 := Finset.card_union_le (S1.filter (fun a => q * q ∣ a * b + 1)) (S13_miss.filter (fun a => q * q ∣ a * b + 1))
      omega
    
    have hQlg_tot : ∑ q ∈ Q_lg, (S_tot.filter (fun a => q * q ∣ a * b + 1)).card ≤ Q_lg.card := by
      calc ∑ q ∈ Q_lg, (S_tot.filter (fun a => q * q ∣ a * b + 1)).card
          ≤ ∑ _q ∈ Q_lg, 1 := by
            apply Finset.sum_le_sum
            intro q hq
            have ⟨hqQ, hgt⟩ := Finset.mem_filter.mp hq
            have ⟨hm, hnb, _, _⟩ := Finset.mem_filter.mp hqQ
            obtain ⟨c, _, hc⟩ := E.prime_sq_dvd_mul_add_one_iff (Nat.mem_primesLE.mp hm).2 hnb
            have hs : S_tot.filter (fun a => q * q ∣ a * b + 1) ⊆ (Icc 1 N).filter (fun a => a % (q * q) = c) := fun a ha => by
              have ⟨haT, hqd⟩ := Finset.mem_filter.mp ha
              exact Finset.mem_filter.mpr ⟨(hStot_mem a haT).1, (hc a).mp hqd⟩
            exact (Finset.card_le_card hs).trans (E.card_Icc_mod_le_one (by omega))
        _ = Q_lg.card := by simp
    
    have hStot_card : S_tot.card ≤
        (S13_miss.filter (fun a => 25 ∣ a * b + 1)).card +
        (S17_miss.filter (fun a => 25 ∣ a * b + 1)).card +
        (S29_miss.filter (fun a => 25 ∣ a * b + 1)).card +
        (∑ q ∈ Q_sm, (S1.filter (fun a => q * q ∣ a * b + 1)).card) +
        (∑ q ∈ Q_sm, (S13_miss.filter (fun a => q * q ∣ a * b + 1)).card) +
        (∑ q ∈ Q_sm, (S17_miss.filter (fun a => q * q ∣ a * b + 1)).card) +
        (∑ q ∈ Q_sm, (S29_miss.filter (fun a => q * q ∣ a * b + 1)).card) +
        Q_lg.card + S_lg.card := by
      have h1 := (Finset.card_le_card hsub_tot).trans (Finset.card_union_le _ _)
      have h2 := Finset.card_union_le
        ((S_tot.filter (fun a => 25 ∣ a * b + 1)) ∪ (Q_sm.biUnion (fun q => S_tot.filter (fun a => q * q ∣ a * b + 1))))
        (Q_lg.biUnion (fun q => S_tot.filter (fun a => q * q ∣ a * b + 1)))
      have h3 := Finset.card_union_le (S_tot.filter (fun a => 25 ∣ a * b + 1))
        (Q_sm.biUnion (fun q => S_tot.filter (fun a => q * q ∣ a * b + 1)))
      have h4 := Finset.card_biUnion_le (s := Q_sm) (t := fun q => S_tot.filter (fun a => q * q ∣ a * b + 1))
      have h5 := Finset.card_biUnion_le (s := Q_lg) (t := fun q => S_tot.filter (fun a => q * q ∣ a * b + 1))
      omega
    
    have hS1_Qsm : ((∑ q ∈ Q_sm, (S1.filter (fun a => q * q ∣ a * b + 1)).card : ℕ) : ℝ) ≤
        (2 / 25 : ℝ) * (N : ℝ) * (1632 / 10000 : ℝ) + 2 * (Q_sm.card : ℝ) := by
      have h := sum_Q_classes_le E (M := 25) (by decide) (by decide) [7, 18] (by simp) S1 hS1_mod
        Q_sm (fun p hp => by
          have ⟨hm, hnb, h2, h5⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hp).1
          exact ⟨(Nat.mem_primesLE.mp hm).2, h2, h5, hnb⟩)
        Q_sm.card (Finset.card_le_card (Finset.filter_subset _ _))
      simp only [List.length_cons, List.length_nil] at h
      norm_num at h ⊢; linarith
    have hQpart : (Q_sm.card : ℝ) + (Q_lg.card : ℝ) ≤ ((Nat.primesLE (N / K)).card : ℝ) := by
      have h1 : Q_sm.card + Q_lg.card = Q.card := Finset.card_filter_add_card_filter_not _
      have h2 : Q.card ≤ (Nat.primesLE (N / K)).card := Finset.card_le_card (Finset.filter_subset _ _)
      exact_mod_cast (h1.le.trans h2)
    have hQsm_ok : ∀ q ∈ Q_sm, q.Prime ∧ q ≠ 2 ∧ q ≠ 5 ∧ ¬ q ∣ b := fun q hq => by
      have ⟨hm, hnb, h2, h5⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hq).1
      exact ⟨(Nat.mem_primesLE.mp hm).2, h2, h5, hnb⟩
    have hQ_sq := primes_sq_le_card E (N := N) Q (fun p hp => (Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1).2)
    have hSL := E.large_any_even (K := K) S_lg hNlo hNhi hb hb_even (fun a ha => by
      have ⟨haT, hno⟩ := Finset.mem_filter.mp ha
      have ⟨haI, hnsq⟩ := hStot_mem a haT
      obtain ⟨p, hp, hpd⟩ := E.exists_prime_sq_dvd hnsq
      have hbig : N < K * p := by by_contra hle; push Not at hle; exact hno p hp hle hpd
      exact ⟨haI, ⟨p, hp, hbig, hpd⟩, hno⟩)
    have hV37 := vCount_ge37_le E hNlo hNhi
    have hStotR : (S_tot.card : ℝ) ≤
        ((S13_miss.filter (fun a => 25 ∣ a * b + 1)).card : ℝ) +
        ((S17_miss.filter (fun a => 25 ∣ a * b + 1)).card : ℝ) +
        ((S29_miss.filter (fun a => 25 ∣ a * b + 1)).card : ℝ) +
        ((∑ q ∈ Q_sm, (S1.filter (fun a => q * q ∣ a * b + 1)).card : ℕ) : ℝ) +
        ((∑ q ∈ Q_sm, (S13_miss.filter (fun a => q * q ∣ a * b + 1)).card : ℕ) : ℝ) +
        ((∑ q ∈ Q_sm, (S17_miss.filter (fun a => q * q ∣ a * b + 1)).card : ℕ) : ℝ) +
        ((∑ q ∈ Q_sm, (S29_miss.filter (fun a => q * q ∣ a * b + 1)).card : ℕ) : ℝ) +
        (Q_lg.card : ℝ) + (S_lg.card : ℝ) := by exact_mod_cast hStot_card
    have hS13_mem : ∀ a ∈ S13, a ∈ Icc 1 N ∧ (a % 25 ≠ 7 ∧ a % 25 ≠ 18) ∧ 13 * 13 ∣ a * a + 1 := fun a ha => by
      have ⟨ha2, h13⟩ := Finset.mem_filter.mp ha
      exact ⟨(Finset.mem_filter.mp ha2).1, (Finset.mem_filter.mp ha2).2.1, h13⟩
    have hS17_mem : ∀ a ∈ S17, a ∈ Icc 1 N ∧ (a % 25 ≠ 7 ∧ a % 25 ≠ 18) ∧ 17 * 17 ∣ a * a + 1 := fun a ha => by
      have ⟨ha1, h17⟩ := Finset.mem_filter.mp ha
      have ha2 := (Finset.mem_filter.mp ha1).1
      exact ⟨(Finset.mem_filter.mp ha2).1, (Finset.mem_filter.mp ha2).2.1, h17⟩
    have hS29_mem : ∀ a ∈ S29, a ∈ Icc 1 N ∧ (a % 25 ≠ 7 ∧ a % 25 ≠ 18) ∧ 29 * 29 ∣ a * a + 1 := fun a ha => by
      have ⟨ha1, h29⟩ := Finset.mem_filter.mp ha
      have ha2 := (Finset.mem_filter.mp (Finset.mem_filter.mp ha1).1).1
      exact ⟨(Finset.mem_filter.mp ha2).1, (Finset.mem_filter.mp ha2).2.1, h29⟩
    rcases hKspec with ⟨rfl, hN40⟩ | ⟨rfl, hN40⟩
    · by_cases hN10 : N ≤ 10000000
      · have hqsm := hQ_sq.1 hN10
        have h13 := caseII_prime_split_le E hNlo (by decide) (by decide) (by decide) (by decide) S13 hS13_mem Q_sm hQsm_ok hqsm
        have h17 := caseII_prime_split_le E hNlo (by decide) (by decide) (by decide) (by decide) S17 hS17_mem Q_sm hQsm_ok hqsm
        have h29 := caseII_prime_split_le E hNlo (by decide) (by decide) (by decide) (by decide) S29 hS29_mem Q_sm hQsm_ok hqsm
        have hQsmR : (Q_sm.card : ℝ) ≤ 446 := by exact_mod_cast hqsm
        have hRlg : (S_lg.card : ℝ) ≤ 12416 := by exact_mod_cast hSL.1 hN10 rfl
        have hSrR := hV37.1 hN10
        have hNloR : (5000000 : ℝ) < N := by exact_mod_cast hNlo
        norm_num [-Nat.cast_sum] at h13 h17 h29 ⊢; linarith
      · have hqsm := hQ_sq.2.1 hN40
        have h13 := caseII_prime_split_le E hNlo (by decide) (by decide) (by decide) (by decide) S13 hS13_mem Q_sm hQsm_ok hqsm
        have h17 := caseII_prime_split_le E hNlo (by decide) (by decide) (by decide) (by decide) S17 hS17_mem Q_sm hQsm_ok hqsm
        have h29 := caseII_prime_split_le E hNlo (by decide) (by decide) (by decide) (by decide) S29 hS29_mem Q_sm hQsm_ok hqsm
        have hQsmR : (Q_sm.card : ℝ) ≤ 1028 := by exact_mod_cast hqsm
        have hRlg : (S_lg.card : ℝ) ≤ 24320 := by exact_mod_cast hSL.2.1 hN40 rfl
        have hSrR := hV37.2.1 hN40
        have hN10R : (10000000 : ℝ) < N := by exact_mod_cast (show 10000000 < N by omega)
        norm_num [-Nat.cast_sum] at h13 h17 h29 ⊢; linarith
    · have hqsm := hQ_sq.2.2 hNhi
      have h13 := caseII_prime_split_le E hNlo (by decide) (by decide) (by decide) (by decide) S13 hS13_mem Q_sm hQsm_ok hqsm
      have h17 := caseII_prime_split_le E hNlo (by decide) (by decide) (by decide) (by decide) S17 hS17_mem Q_sm hQsm_ok hqsm
      have h29 := caseII_prime_split_le E hNlo (by decide) (by decide) (by decide) (by decide) S29 hS29_mem Q_sm hQsm_ok hqsm
      have hQsmR : (Q_sm.card : ℝ) ≤ 1900 := by exact_mod_cast hqsm
      have hRlg : (S_lg.card : ℝ) ≤ 66496 := by exact_mod_cast hSL.2.2 rfl
      have hSrR := hV37.2.2
      have hN40R : (40000000 : ℝ) < N := by exact_mod_cast hN40
      norm_num [-Nat.cast_sum] at h13 h17 h29 ⊢; linarith
  by_cases hN40 : N ≤ 40000000
  · exact hK_bound 40 (Or.inl ⟨rfl, hN40⟩)
  · exact hK_bound 48 (Or.inr ⟨rfl, by omega⟩)

theorem assemble_H1_from_engine (E : VerifiedEngine) : OMA.R_Erdos848_erdos_848_R1_H2_R1.H1 := by
  intro N hNlo hNhi W key hWsub _hWcard _hWinj _hWpairs hmw7 hmw18
  let C := (Icc 1 N).filter fun x =>
    ¬ Squarefree (x * x + 1) ∧ (∀ w ∈ W, ¬ Squarefree (x * w + 1)) ∧ ∃ w ∈ W, key w = key x ∧ w ≤ x
  have hkey_eq : ∀ {x y : ℕ}, key x = key y →
      (x % 25 = 7 ↔ y % 25 = 7) ∧ (x % 25 = 18 ↔ y % 25 = 18) ∧ x % 4 = y % 4 := by
    intro x y h
    dsimp only [key] at h
    split_ifs at h <;> omega
  by_cases hstar_ex : ∃ b ∈ W, b % 25 ≠ 7 ∧ b % 25 ≠ 18
  · by_cases heven_ex : ∃ b ∈ W, (b % 25 ≠ 7 ∧ b % 25 ≠ 18) ∧ b % 2 = 0
    · 
      obtain ⟨b, hbW, hstar, hbe⟩ := heven_ex
      have hsub : C ⊆
          ((Icc 1 N).filter (fun a => (a % 25 = 7 ∨ a % 25 = 18) ∧ ¬ Squarefree (a * b + 1))) ∪
          ((Icc 1 N).filter (fun a => (a % 25 ≠ 7 ∧ a % 25 ≠ 18) ∧ ¬ Squarefree (a * b + 1) ∧ ¬ Squarefree (a * a + 1))) := by
        intro x hx
        have ⟨hxI, hnsq, hall, _⟩ := Finset.mem_filter.mp hx
        have hxb := hall b hbW
        by_cases h718 : x % 25 = 7 ∨ x % 25 = 18
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxI, h718, hxb⟩)
        · push Not at h718
          exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxI, h718, hxb, hnsq⟩)
      exact ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _)).trans
        (caseII_all_bound E hNlo hNhi (hWsub hbW) hstar hbe)
    · 
      push Not at heven_ex
      have hstar_odd : ∀ w ∈ W, (w % 25 ≠ 7 ∧ w % 25 ≠ 18) → w % 2 = 1 := fun w hw hst => by
        have := heven_ex w hw hst; omega
      by_cases hboth : (∃ b₁ ∈ W, (b₁ % 25 ≠ 7 ∧ b₁ % 25 ≠ 18) ∧ b₁ % 4 = 1) ∧
          (∃ b₃ ∈ W, (b₃ % 25 ≠ 7 ∧ b₃ % 25 ≠ 18) ∧ b₃ % 4 = 3)
      · 
        obtain ⟨⟨b₁, hb₁W, hst₁, hm₁⟩, ⟨b₃, hb₃W, hst₃, hm₃⟩⟩ := hboth
        have hsub : C ⊆
            (((Icc 1 N).filter (fun a => ((a % 25 = 7 ∨ a % 25 = 18) ∧ (a % 4 = 1 ∨ a % 2 = 0)) ∧ ¬ Squarefree (a * b₁ + 1))) ∪
             ((Icc 1 N).filter (fun a => ((a % 25 = 7 ∨ a % 25 = 18) ∧ a % 4 = 3) ∧ ¬ Squarefree (a * b₃ + 1)))) ∪
            ((Icc 1 N).filter (fun x => ((x % 25 ≠ 7 ∧ x % 25 ≠ 18) ∧ x % 2 = 1) ∧ ¬ Squarefree (x * x + 1))) := by
          intro x hx
          have ⟨hxI, hnsq, hall, w, hwW, hkw, _⟩ := Finset.mem_filter.mp hx
          have ⟨hk7, hk18, hk4⟩ := hkey_eq hkw
          by_cases h718 : x % 25 = 7 ∨ x % 25 = 18
          · apply Finset.mem_union_left
            by_cases hx3 : x % 4 = 3
            · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxI, ⟨h718, hx3⟩, hall b₃ hb₃W⟩)
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxI, ⟨h718, by omega⟩, hall b₁ hb₁W⟩)
          · push Not at h718
            have hwst : w % 25 ≠ 7 ∧ w % 25 ≠ 18 := ⟨fun h => h718.1 (hk7.mp h), fun h => h718.2 (hk18.mp h)⟩
            have hwodd := hstar_odd w hwW hwst
            exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxI, ⟨h718, by omega⟩, hnsq⟩)
        have hc := ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _)).trans
          (Nat.add_le_add_right (Finset.card_union_le _ _) _)
        exact hc.trans (caseIII1_bound E hNlo hNhi (hWsub hb₁W) hst₁ hm₁ (hWsub hb₃W) hst₃ hm₃)
      · 
        obtain ⟨b, hbW, hstb⟩ := hstar_ex
        have hbo := hstar_odd b hbW hstb
        let r := b % 4
        have hr : r = 1 ∨ r = 3 := by omega
        have hall_r : ∀ w ∈ W, (w % 25 ≠ 7 ∧ w % 25 ≠ 18) → w % 4 = r := by
          intro w hw hstw
          have hwo := hstar_odd w hw hstw
          by_contra hne
          apply hboth
          rcases hr with hr1 | hr3
          · exact ⟨⟨b, hbW, hstb, hr1⟩, ⟨w, hw, hstw, by omega⟩⟩
          · exact ⟨⟨w, hw, hstw, by omega⟩, ⟨b, hbW, hstb, hr3⟩⟩
        by_cases h718_even : ∃ b' ∈ W, (b' % 25 = 7 ∨ b' % 25 = 18) ∧ b' % 2 = 0
        · 
          obtain ⟨b', hb'W, hb'718, hb'e⟩ := h718_even
          have hrun : ∀ r₁ r₂ : ℕ, (r₁ = 7 ∧ r₂ = 18 ∧ b' % 25 = 7 ∨ r₁ = 18 ∧ r₂ = 7 ∧ b' % 25 = 18) →
              C.card ≤ ((Icc 1 N).filter (fun a => a % 25 = 7)).card := by
            intro r₁ r₂ hr12
            have hsub : C ⊆
                ((((Icc 1 N).filter (fun a => a % 25 = r₁ ∧ a % 4 = 4 - r)) ∪
                  ((Icc 1 N).filter (fun a => (a % 25 = r₁ ∧ (a % 4 = r ∨ a % 2 = 0)) ∧ ¬ Squarefree (a * b + 1)))) ∪
                  ((Icc 1 N).filter (fun a => a % 25 = r₂ ∧ ¬ Squarefree (a * b' + 1)))) ∪
                ((Icc 1 N).filter (fun x => ((x % 25 ≠ 7 ∧ x % 25 ≠ 18) ∧ x % 4 = r) ∧ ¬ Squarefree (x * x + 1))) := by
              intro x hx
              have ⟨hxI, hnsq, hall, w, hwW, hkw, _⟩ := Finset.mem_filter.mp hx
              have ⟨hk7, hk18, hk4⟩ := hkey_eq hkw
              by_cases hxr1 : x % 25 = r₁
              · apply Finset.mem_union_left; apply Finset.mem_union_left
                by_cases hx4 : x % 4 = 4 - r
                · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxI, hxr1, hx4⟩)
                · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxI, ⟨hxr1, by omega⟩, hall b hbW⟩)
              · by_cases hxr2 : x % 25 = r₂
                · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxI, hxr2, hall b' hb'W⟩))
                · have hxst : x % 25 ≠ 7 ∧ x % 25 ≠ 18 := by rcases hr12 with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> omega
                  have hwst : w % 25 ≠ 7 ∧ w % 25 ≠ 18 := ⟨fun h => hxst.1 (hk7.mp h), fun h => hxst.2 (hk18.mp h)⟩
                  have hwr := hall_r w hwW hwst
                  exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxI, ⟨hxst, by omega⟩, hnsq⟩)
            have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
            have h2 := Finset.card_union_le
              (((Icc 1 N).filter (fun a => a % 25 = r₁ ∧ a % 4 = 4 - r)) ∪
                ((Icc 1 N).filter (fun a => (a % 25 = r₁ ∧ (a % 4 = r ∨ a % 2 = 0)) ∧ ¬ Squarefree (a * b + 1))))
              ((Icc 1 N).filter (fun a => a % 25 = r₂ ∧ ¬ Squarefree (a * b' + 1)))
            have h3 := Finset.card_union_le
              ((Icc 1 N).filter (fun a => a % 25 = r₁ ∧ a % 4 = 4 - r))
              ((Icc 1 N).filter (fun a => (a % 25 = r₁ ∧ (a % 4 = r ∨ a % 2 = 0)) ∧ ¬ Squarefree (a * b + 1)))
            have hle : C.card ≤
                ((Icc 1 N).filter (fun a => a % 25 = r₁ ∧ a % 4 = 4 - r)).card +
                ((Icc 1 N).filter (fun a => (a % 25 = r₁ ∧ (a % 4 = r ∨ a % 2 = 0)) ∧ ¬ Squarefree (a * b + 1))).card +
                ((Icc 1 N).filter (fun a => a % 25 = r₂ ∧ ¬ Squarefree (a * b' + 1))).card +
                ((Icc 1 N).filter (fun x => ((x % 25 ≠ 7 ∧ x % 25 ≠ 18) ∧ x % 4 = r) ∧ ¬ Squarefree (x * x + 1))).card := by
              omega
            exact hle.trans (caseIII2b_bound E hNlo hNhi (hWsub hbW) hstb rfl hr (hWsub hb'W) hb'e hr12)
          rcases hb'718 with h7 | h18
          · exact hrun 7 18 (Or.inl ⟨rfl, rfl, h7⟩)
          · exact hrun 18 7 (Or.inr ⟨rfl, rfl, h18⟩)
        · 
          push Not at h718_even
          have hsub : C ⊆
              (((Icc 1 N).filter (fun a => (a % 25 = 7 ∨ a % 25 = 18) ∧ a % 4 = 4 - r)) ∪
               ((Icc 1 N).filter (fun a => ((a % 25 = 7 ∨ a % 25 = 18) ∧ a % 4 = r) ∧ ¬ Squarefree (a * b + 1)))) ∪
              ((Icc 1 N).filter (fun x => ((x % 25 ≠ 7 ∧ x % 25 ≠ 18) ∧ x % 4 = r) ∧ ¬ Squarefree (x * x + 1))) := by
            intro x hx
            have ⟨hxI, hnsq, hall, w, hwW, hkw, _⟩ := Finset.mem_filter.mp hx
            have ⟨hk7, hk18, hk4⟩ := hkey_eq hkw
            by_cases h718 : x % 25 = 7 ∨ x % 25 = 18
            · apply Finset.mem_union_left
              have hw718 : w % 25 = 7 ∨ w % 25 = 18 := by
                rcases h718 with h7 | h18
                · exact Or.inl (hk7.mpr h7)
                · exact Or.inr (hk18.mpr h18)
              have hwne0 := h718_even w hwW hw718
              have hxodd : x % 4 = r ∨ x % 4 = 4 - r := by omega
              rcases hxodd with hxr | hx4r
              · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxI, ⟨h718, hxr⟩, hall b hbW⟩)
              · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxI, h718, hx4r⟩)
            · push Not at h718
              have hwst : w % 25 ≠ 7 ∧ w % 25 ≠ 18 := ⟨fun h => h718.1 (hk7.mp h), fun h => h718.2 (hk18.mp h)⟩
              have hwr := hall_r w hwW hwst
              exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxI, ⟨h718, by omega⟩, hnsq⟩)
          have hc := ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _)).trans
            (Nat.add_le_add_right (Finset.card_union_le _ _) _)
          exact hc.trans (caseIII2a_bound E hNlo hNhi (hWsub hbW) hstb rfl hr)
  · 
    push Not at hstar_ex
    obtain ⟨w₁₈, hw₁₈W, hw₁₈ne7⟩ := hmw7
    obtain ⟨w₇, hw₇W, hw₇ne18⟩ := hmw18
    have hw₁₈ : w₁₈ % 25 = 18 := by
      have := hstar_ex w₁₈ hw₁₈W; by_contra h; exact hw₁₈ne7 (by by_contra h7; exact h (this h7))
    have hw₇ : w₇ % 25 = 7 := by
      have := hstar_ex w₇ hw₇W; by_contra h7; exact hw₇ne18 (this h7)
    have hsub : C ⊆
        ((Icc 1 N).filter (fun a => a % 25 = 7 ∧ ¬ Squarefree (a * w₁₈ + 1))) ∪
        ((Icc 1 N).filter (fun a => a % 25 = 18 ∧ ¬ Squarefree (a * w₇ + 1))) := by
      intro x hx
      have ⟨hxI, _, hall, w, hwW, hkw, _⟩ := Finset.mem_filter.mp hx
      have ⟨hk7, hk18, _⟩ := hkey_eq hkw
      by_cases hx7 : x % 25 = 7
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxI, hx7, hall w₁₈ hw₁₈W⟩)
      · have hwne7 : w % 25 ≠ 7 := fun h => hx7 (hk7.mp h)
        have hw18 : w % 25 = 18 := hstar_ex w hwW hwne7
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxI, hk18.mp hw18, hall w₇ hw₇W⟩)
    have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h1 := one_class_caseIb E (r := 7) hNlo hNhi (hWsub hw₁₈W) (by omega) (by decide) (by omega)
    have h2 := one_class_caseIb E (r := 18) hNlo hNhi (hWsub hw₇W) (by omega) (by decide) (by omega)
    exact le_trans (show C.card ≤ (N - 7) / 25 by omega) (E.c7_lower N)


end OMA.P_Erdos848_R1_H2_R1_H1
end Middle848

import MiddleCasesA848

namespace Middle848

open scoped BigOperators Finset Nat.Prime
namespace OMA.P_Erdos848_R1_H2_R1_H1
open Finset
open scoped Classical

lemma vCount_odd_le (E : VerifiedEngine) {N : ℕ} (hNlo : 5000000 < N) (hNhi : N < 160000000) :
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

lemma vCount_even_le (E : VerifiedEngine) {N : ℕ} (hNlo : 5000000 < N) (hNhi : N < 160000000) :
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

lemma mod100_of_mod25_mod4 {a r25 r4 : ℕ} (h25 : r25 < 25) (h4 : r4 < 4)
    (ha25 : a % 25 = r25) (ha4 : a % 4 = r4) :
    a % 100 = (Nat.chineseRemainder (by decide : Nat.Coprime 25 4) r25 r4).val % 100 := by
  let hx := Nat.chineseRemainder (by decide : Nat.Coprime 25 4) r25 r4
  have hm25 : a ≡ hx.val [MOD 25] :=
    (show a ≡ r25 [MOD 25] by change a % 25 = r25 % 25; rw [ha25, Nat.mod_eq_of_lt h25]).trans hx.property.1.symm
  have hm4 : a ≡ hx.val [MOD 4] :=
    (show a ≡ r4 [MOD 4] by change a % 4 = r4 % 4; rw [ha4, Nat.mod_eq_of_lt h4]).trans hx.property.2.symm
  exact (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 25 4)).mp ⟨hm25, hm4⟩

lemma c7_lower_real (E : VerifiedEngine) {N : ℕ} (hNlo : 5000000 < N) {x : ℕ}
    (hx : (x : ℝ) ≤ (N : ℝ) / 25 - 2) : x ≤ ((Icc 1 N).filter (fun a => a % 25 = 7)).card := by
  have hN7 : (N : ℝ) / 25 - 2 ≤ (((N - 7) / 25 : ℕ) : ℝ) := by
    have h1 : N - 7 < ((N - 7) / 25) * 25 + 25 := Nat.lt_div_mul_add (by decide)
    have h2 : (N : ℝ) - 7 ≤ (((N - 7) / 25 * 25 + 25 : ℕ) : ℝ) := by
      have hcast : ((N - 7 : ℕ) : ℝ) ≤ (((N - 7) / 25 * 25 + 25 : ℕ) : ℝ) := by exact_mod_cast h1.le
      rw [Nat.cast_sub (by omega)] at hcast; simpa using hcast
    push_cast at h2; linarith
  have hle : (x : ℝ) ≤ (((N - 7) / 25 : ℕ) : ℝ) := hx.trans hN7
  exact le_trans (by exact_mod_cast hle) (E.c7_lower N)

lemma caseIII2a_bound (E : VerifiedEngine) {N b r : ℕ}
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

lemma caseIII1_bound (E : VerifiedEngine) {N b₁ b₃ : ℕ}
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

end OMA.P_Erdos848_R1_H2_R1_H1
end Middle848

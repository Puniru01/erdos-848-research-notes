import Mathlib.Data.Nat.Squarefree
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

namespace Middle848
open scoped BigOperators Finset Nat.Prime
namespace OMA.P_Erdos848_R1_H2_R1_H1
open Finset

private def isQRBool (q d : ℕ) : Bool :=
  if q == 2 then d % 2 == 1
  else d % q != 0 && (d % q) ^ ((q - 1) / 2) % q == 1

private lemma isQRBool_of_eq {b d p a q : ℕ} (hq : q.Prime) (hqb : q ∣ b)
    (heq : d * p ^ 2 = b * a + 1) : isQRBool q d = true := by
  have hcop : ¬ q ∣ d := by
    intro hqd
    have h1 : q ∣ d * p ^ 2 := dvd_mul_of_dvd_left hqd _
    rw [heq] at h1
    have h2 : q ∣ b * a := dvd_mul_of_dvd_left hqb _
    exact hq.one_lt.ne' (Nat.dvd_one.mp ((Nat.dvd_add_right h2).mp h1))
  have hcop_p : ¬ q ∣ p := by
    intro hqp
    have h1 : q ∣ d * p ^ 2 := dvd_mul_of_dvd_right (dvd_pow hqp (by decide)) d
    rw [heq] at h1
    have h2 : q ∣ b * a := dvd_mul_of_dvd_left hqb _
    exact hq.one_lt.ne' (Nat.dvd_one.mp ((Nat.dvd_add_right h2).mp h1))
  unfold isQRBool
  by_cases hq2 : q = 2
  · subst hq2
    simp only [beq_self_eq_true, ↓reduceIte, beq_iff_eq]
    have : d % 2 ≠ 0 := fun h => hcop (Nat.dvd_of_mod_eq_zero h)
    omega
  · simp only [beq_iff_eq, hq2, ↓reduceIte, Bool.and_eq_true, bne_iff_ne, ne_eq]
    refine ⟨fun h => hcop (Nat.dvd_of_mod_eq_zero h), ?_⟩
    have : Fact q.Prime := ⟨hq⟩
    have hq_odd : q % 2 = 1 := Nat.odd_iff.mp (hq.odd_of_ne_two hq2)
    have h2e : 2 * ((q - 1) / 2) = q - 1 := by omega
    have hmod : (d : ZMod q) * (p : ZMod q) ^ 2 = 1 := by
      have h1 : ((d * p ^ 2 : ℕ) : ZMod q) = ((b * a + 1 : ℕ) : ZMod q) := by rw [heq]
      push_cast at h1
      have hb0 : (b : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff b q).mpr hqb
      rw [hb0, zero_mul, zero_add] at h1
      exact h1
    have hp0 : (p : ZMod q) ≠ 0 := by
      intro h; exact hcop_p ((ZMod.natCast_eq_zero_iff p q).mp h)
    have hflt : (p : ZMod q) ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one hp0
    have hpow : (d : ZMod q) ^ ((q - 1) / 2) = 1 := by
      have hmul : ((d : ZMod q) * (p : ZMod q) ^ 2) ^ ((q - 1) / 2) = 1 := by rw [hmod, one_pow]
      rw [mul_pow, ← pow_mul, h2e, hflt, mul_one] at hmul
      exact hmul
    have hval : ((d % q) ^ ((q - 1) / 2) % q : ℕ) = ((d : ZMod q) ^ ((q - 1) / 2)).val := by
      rw [← ZMod.val_natCast, Nat.cast_pow, ZMod.natCast_mod]
    rw [hval, hpow]
    exact ZMod.val_one q

private lemma div_sqfree_and_bound {N K b a p : ℕ} (hN : K * K ≤ N) (ha : a ≤ N) (hb : b ≤ N)
    (hbig : N < K * p) (hdvd : p * p ∣ b * a + 1)
    (hno_small : ∀ q : ℕ, q.Prime → K * q ≤ N → ¬ q * q ∣ b * a + 1) :
    let d := (b * a + 1) / (p * p)
    1 ≤ d ∧ d ≤ K * K ∧ Squarefree d ∧ d * p ^ 2 = b * a + 1 := by
  dsimp only
  set d := (b * a + 1) / (p * p)
  have heq : d * p ^ 2 = b * a + 1 := by
    rw [pow_two]; exact Nat.div_mul_cancel hdvd
  have hd1 : 1 ≤ d := by
    rcases Nat.eq_zero_or_pos d with hd0 | hdpos
    · rw [hd0, zero_mul] at heq; omega
    · exact hdpos
  have hd_le : d ≤ K * K := by
    have h1 : b * a + 1 ≤ N * N + 1 := by nlinarith
    have h2 : (N + 1) * (N + 1) ≤ (K * p) * (K * p) := Nat.mul_le_mul hbig hbig
    have h3 : d * (p * p) < (K * K) * (p * p) := by
      have : b * a + 1 < (N + 1) * (N + 1) := by nlinarith
      nlinarith [show d * (p * p) = b * a + 1 by rw [← pow_two]; exact heq]
    exact (Nat.lt_of_mul_lt_mul_right h3).le
  have hsqf : Squarefree d := by
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have hq_le : q * q ≤ d := Nat.le_of_dvd (by omega) hqq
    have hq_le_K : q ≤ K := by nlinarith
    have hKq : K * q ≤ N := le_trans (Nat.mul_le_mul_left K hq_le_K) hN
    have hq_dvd_ba : q * q ∣ b * a + 1 := by
      rw [← heq]; exact dvd_mul_of_dvd_left hqq _
    exact hno_small q hq hKq hq_dvd_ba
  exact ⟨hd1, hd_le, hsqf, heq⟩

private lemma div_mod4_eq_one_of_four_dvd {b a d p : ℕ} (h4 : 4 ∣ b) (hp : p.Prime) (hp2 : 2 < p)
    (heq : d * p ^ 2 = b * a + 1) : d % 4 = 1 := by
  have hp_odd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have hp2_mod4 : p ^ 2 % 4 = 1 := by
    have : p = 2 * (p / 2) + 1 := by omega
    rw [this]; ring_nf; omega
  have hba_mod4 : (b * a + 1) % 4 = 1 := by
    obtain ⟨k, rfl⟩ := h4
    rw [show 4 * k * a + 1 = 1 + 4 * (k * a) by ring]; omega
  have h1 : ((d % 4) * (p ^ 2 % 4)) % 4 = 1 := by
    rw [← Nat.mul_mod, heq, hba_mod4]
  rw [hp2_mod4, mul_one, Nat.mod_mod] at h1
  exact h1

open scoped Classical

private lemma diagnose_dmem_base {N K b : ℕ} (S : Finset ℕ) (hNlo : 5000000 < N) (hNhi : N < 160000000)
    (hb : b ∈ Icc 1 N) (h2b : 2 ∣ b)
    (hS : ∀ a ∈ S, a ∈ Icc 1 N ∧
      (∃ p, p.Prime ∧ N < K * p ∧ p * p ∣ a * b + 1) ∧
      (∀ q, q.Prime → K * q ≤ N → ¬ q * q ∣ a * b + 1)) : ∀ (K0 : ℕ), K = K0 → (K0 = 40 ∨ K0 = 48) →
      ∀ a ∈ S, ∀ p : ℕ, p.Prime → N < K * p → p * p ∣ b * a + 1 →
      1 ≤ (b * a + 1) / (p * p) ∧ (b * a + 1) / (p * p) ≤ K0 * K0 ∧
      Squarefree ((b * a + 1) / (p * p)) ∧
      ((b * a + 1) / (p * p)) % 2 = 1 ∧ (4 ∣ b → ((b * a + 1) / (p * p)) % 4 = 1) := by
  have hb_le : b ≤ N := (Finset.mem_Icc.mp hb).2
  intro K0 hKeq hK4048 a ha p hp hbig hpd
  have hdiv := div_sqfree_and_bound (by rcases hK4048 with rfl | rfl <;> omega)
    (Finset.mem_Icc.mp (hS a ha).1).2 hb_le (hKeq ▸ hbig) hpd (by simpa [hKeq, mul_comm b a] using (hS a ha).2.2)
  have hqr2 := isQRBool_of_eq Nat.prime_two h2b hdiv.2.2.2
  simp only [isQRBool, beq_self_eq_true, ↓reduceIte, beq_iff_eq] at hqr2
  have hp2 : 2 < p := by subst hKeq; rcases hK4048 with rfl | rfl <;> omega
  exact ⟨hdiv.1, hdiv.2.1, hdiv.2.2.1, hqr2, fun h4 => div_mod4_eq_one_of_four_dvd h4 hp hp2 hdiv.2.2.2⟩
end OMA.P_Erdos848_R1_H2_R1_H1
end Middle848

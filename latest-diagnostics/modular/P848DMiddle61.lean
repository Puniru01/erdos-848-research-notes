import P848DMiddle60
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
lemma large_mod25_even_impl {N K b : ℕ} (S : Finset ℕ) (hNlo : 5000000 < N) (hNhi : N < 160000000)
    (hb : b ∈ Icc 1 N) (h2b : 2 ∣ b) (h5b : ¬ 5 ∣ b)
    (hS : ∀ a ∈ S, a ∈ Icc 1 N ∧ (a * b + 1) % 25 = 2 ∧
      (∃ p, p.Prime ∧ N < K * p ∧ p * p ∣ a * b + 1) ∧
      (∀ q, q.Prime → K * q ≤ N → ¬ q * q ∣ a * b + 1)) :
    (N ≤ 10000000 → K = 40 → S.card ≤ 8896) ∧
    (N ≤ 40000000 → K = 40 → S.card ≤ 17792) ∧
    (K = 48 → S.card ≤ 49920) := by
  have hb_pos : 0 < b := (Finset.mem_Icc.mp hb).1
  have hb_le : b ≤ N := (Finset.mem_Icc.mp hb).2
  have hS' : ∀ a ∈ S, a ∈ Icc 1 N ∧ (∃ p, p.Prime ∧ N < K * p ∧ p * p ∣ b * a + 1) ∧
      (∀ q, q.Prime → K * q ≤ N → ¬ q * q ∣ b * a + 1) := fun a ha => by
    have ⟨h1, _, h3, h4⟩ := hS a ha; simpa [mul_comm b a] using And.intro h1 (And.intro h3 h4)
  have hDmem_base : ∀ (K0 : ℕ), K = K0 → (K0 = 40 ∨ K0 = 48) →
      ∀ a ∈ S, ∀ p : ℕ, p.Prime → N < K * p → p * p ∣ b * a + 1 →
      1 ≤ (b * a + 1) / (p * p) ∧ (b * a + 1) / (p * p) ≤ K0 * K0 ∧
      Squarefree ((b * a + 1) / (p * p)) ∧ (((b * a + 1) / (p * p)) * p ^ 2) % 25 = 2 ∧
      ((b * a + 1) / (p * p)) % 2 = 1 ∧ (4 ∣ b → ((b * a + 1) / (p * p)) % 4 = 1) := by
    intro K0 hKeq hK4048 a ha p hp hbig hpd
    have hdiv := div_sqfree_and_bound (by rcases hK4048 with rfl | rfl <;> omega)
      (Finset.mem_Icc.mp (hS a ha).1).2 hb_le (hKeq ▸ hbig) hpd (by simpa [hKeq, mul_comm b a] using (hS a ha).2.2.2)
    have hqr2 := isQRBool_of_eq Nat.prime_two h2b hdiv.2.2.2
    simp only [isQRBool, beq_self_eq_true, ↓reduceIte, beq_iff_eq] at hqr2
    have hp2 : 2 < p := by subst hKeq; rcases hK4048 with rfl | rfl <;> omega
    exact ⟨hdiv.1, hdiv.2.1, hdiv.2.2.1, by rw [hdiv.2.2.2, mul_comm b a]; exact (hS a ha).2.1,
      hqr2, fun h4 => div_mod4_eq_one_of_four_dvd h4 hp hp2 hdiv.2.2.2⟩
  have hfib_base : ∀ (K0 : ℕ), K = K0 → K0 ≤ 48 → ∀ d, (d % 5 = 2 ∨ d % 5 = 3) →
      ∀ (T : Finset ℕ) (p : ℕ → ℕ),
      (∀ a ∈ T, a ∈ S ∧ d * (p a) ^ 2 = b * a + 1 ∧ N < K * p a) →
      (∀ x ∈ T, ∀ y ∈ T, (b : ℤ) ∣ 2 * ((p y : ℤ) - (p x : ℤ))) → T.card ≤ 2 * 1 := by
    intro K0 hKeq hK48 d hd5 T p hT hdiv
    simpa using fibre_mod25_le_two hb_pos hK48 (by omega) h5b T p
      (fun a ha => (Finset.mem_Icc.mp (hS a (hT a ha).1).1).2)
      (fun a ha => (hT a ha).2.1)
      (fun a ha => by rw [mul_comm b a]; exact (hS a (hT a ha).1).2.1)
      (fun a ha => hKeq ▸ (hT a ha).2.2) hdiv
  refine ⟨fun h10 hK => ?_, fun h40 hK => ?_, fun hK => ?_⟩
  · by_cases h4b : 4 ∣ b
    · refine large_prime_qr_master (K := 40) (N_hi := 10000000) (prod0 := 4) (mult_base := 8) (key_extra := 2)
        [3, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47] [53, 59, 61, 67]
        (D_mod25_40.filter (fun d => d % 4 == 1)) (fun _ => 1)
        (by omega) h10 (fun heq => by subst heq; exact ⟨400000, by norm_num⟩) hb
        (by decide) (by decide) h4b (by decide) (by decide) (by decide)
        (by decide) prime_chain_53 (fun q hq hqb hqn4 hnot _ => by
          have hchk : ∀ n : Fin 53, n.val.Prime → n.val ∈ ([2, 5, 3, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47] : List ℕ) := by decide +kernel
          exact prime_cover_helper _ hq (fun hm => by
            rcases List.mem_cons.mp hm with rfl | hm1
            · exact hqn4 (by decide)
            · rcases List.mem_cons.mp hm1 with rfl | hr
              · exact h5b hqb
              · exact hnot hr) hchk)
        (by decide) (D_mod25_40_nd.filter _) (by simp [h4b] <;> decide +kernel) cert_ib_even4_10M S (hK ▸ hS')
        (fun a ha p hp hbig hpd => by
          have h := hDmem_base 40 hK (Or.inl rfl) a ha p hp (hK ▸ hbig) hpd
          exact List.mem_filter.mpr ⟨(mem_D_mod25_of_div (Or.inl rfl) h.1 h.2.1 h.2.2.1 h.2.2.2.1).1 rfl, by simp [h.2.2.2.2.2 h4b]⟩)
        (fun d hd T p hT hdiv => hfib_base 40 hK (by decide) d (by
          have := (List.mem_filter.mp (List.mem_filter.mp hd).1).2; simp at this; exact this.1.2) T p
          (fun a ha => ⟨(hT a ha).1, (hT a ha).2.1, hK ▸ (hT a ha).2.2⟩) hdiv)
    · refine le_trans (large_prime_qr_master (K := 40) (N_hi := 10000000) (prod0 := 2) (mult_base := 4) (key_extra := 2)
        [3, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47] [53, 59, 61, 67]
        (D_mod25_40.filter (fun d => d % 2 == 1)) (fun _ => 1)
        (by omega) h10 (fun heq => by subst heq; exact ⟨400000, by norm_num⟩) hb
        (by decide) (by decide) h2b (by decide) (by decide) (by decide)
        (by decide) prime_chain_53 (fun q hq hqb hqn2 hnot _ => by
          have hchk : ∀ n : Fin 53, n.val.Prime → n.val ∈ ([2, 5, 3, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47] : List ℕ) := by decide +kernel
          exact prime_cover_helper _ hq (fun hm => by
            rcases List.mem_cons.mp hm with rfl | hm1
            · exact hqn2 (by decide)
            · rcases List.mem_cons.mp hm1 with rfl | hr
              · exact h5b hqb
              · exact hnot hr) hchk)
        (by decide) (D_mod25_40_nd.filter _) (by simp [h4b] <;> decide +kernel) cert_ib_even2_10M S (hK ▸ hS')
        (fun a ha p hp hbig hpd => by
          have h := hDmem_base 40 hK (Or.inl rfl) a ha p hp (hK ▸ hbig) hpd
          exact List.mem_filter.mpr ⟨(mem_D_mod25_of_div (Or.inl rfl) h.1 h.2.1 h.2.2.1 h.2.2.2.1).1 rfl, by simp [h.2.2.2.2.1]⟩)
        (fun d hd T p hT hdiv => hfib_base 40 hK (by decide) d (by
          have := (List.mem_filter.mp (List.mem_filter.mp hd).1).2; simp at this; exact this.1.2) T p
          (fun a ha => ⟨(hT a ha).1, (hT a ha).2.1, hK ▸ (hT a ha).2.2⟩) hdiv)) (by decide)
  · by_cases h4b : 4 ∣ b
    · refine large_prime_qr_master (K := 40) (N_hi := 40000000) (prod0 := 4) (mult_base := 8) (key_extra := 2)
        [3, 7, 11, 13, 17, 19, 23, 29, 31] [37, 41, 43, 47, 53]
        (D_mod25_40.filter (fun d => d % 4 == 1)) (fun _ => 1)
        (by omega) h40 (fun heq => by subst heq; exact ⟨1600000, by norm_num⟩) hb
        (by decide) (by decide) h4b (by decide) (by decide) (by decide)
        (by decide) prime_chain_37 (fun q hq hqb hqn4 hnot _ => by
          have hchk : ∀ n : Fin 37, n.val.Prime → n.val ∈ ([2, 5, 3, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ) := by decide +kernel
          exact prime_cover_helper _ hq (fun hm => by
            rcases List.mem_cons.mp hm with rfl | hm1
            · exact hqn4 (by decide)
            · rcases List.mem_cons.mp hm1 with rfl | hr
              · exact h5b hqb
              · exact hnot hr) hchk)
        (by decide) (D_mod25_40_nd.filter _) (by simp [h4b] <;> decide +kernel) cert_ib_even4_40M S (hK ▸ hS')
        (fun a ha p hp hbig hpd => by
          have h := hDmem_base 40 hK (Or.inl rfl) a ha p hp (hK ▸ hbig) hpd
          exact List.mem_filter.mpr ⟨(mem_D_mod25_of_div (Or.inl rfl) h.1 h.2.1 h.2.2.1 h.2.2.2.1).1 rfl, by simp [h.2.2.2.2.2 h4b]⟩)
        (fun d hd T p hT hdiv => hfib_base 40 hK (by decide) d (by
          have := (List.mem_filter.mp (List.mem_filter.mp hd).1).2; simp at this; exact this.1.2) T p
          (fun a ha => ⟨(hT a ha).1, (hT a ha).2.1, hK ▸ (hT a ha).2.2⟩) hdiv)
    · refine le_trans (large_prime_qr_master (K := 40) (N_hi := 40000000) (prod0 := 2) (mult_base := 4) (key_extra := 2)
        [3, 7, 11, 13, 17, 19, 23, 29, 31] [37, 41, 43, 47, 53]
        (D_mod25_40.filter (fun d => d % 2 == 1)) (fun _ => 1)
        (by omega) h40 (fun heq => by subst heq; exact ⟨1600000, by norm_num⟩) hb
        (by decide) (by decide) h2b (by decide) (by decide) (by decide)
        (by decide) prime_chain_37 (fun q hq hqb hqn2 hnot _ => by
          have hchk : ∀ n : Fin 37, n.val.Prime → n.val ∈ ([2, 5, 3, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ) := by decide +kernel
          exact prime_cover_helper _ hq (fun hm => by
            rcases List.mem_cons.mp hm with rfl | hm1
            · exact hqn2 (by decide)
            · rcases List.mem_cons.mp hm1 with rfl | hr
              · exact h5b hqb
              · exact hnot hr) hchk)
        (by decide) (D_mod25_40_nd.filter _) (by simp [h4b] <;> decide +kernel) cert_ib_even2_40M S (hK ▸ hS')
        (fun a ha p hp hbig hpd => by
          have h := hDmem_base 40 hK (Or.inl rfl) a ha p hp (hK ▸ hbig) hpd
          exact List.mem_filter.mpr ⟨(mem_D_mod25_of_div (Or.inl rfl) h.1 h.2.1 h.2.2.1 h.2.2.2.1).1 rfl, by simp [h.2.2.2.2.1]⟩)
        (fun d hd T p hT hdiv => hfib_base 40 hK (by decide) d (by
          have := (List.mem_filter.mp (List.mem_filter.mp hd).1).2; simp at this; exact this.1.2) T p
          (fun a ha => ⟨(hT a ha).1, (hT a ha).2.1, hK ▸ (hT a ha).2.2⟩) hdiv)) (by decide)
  · by_cases h4b : 4 ∣ b
    · refine le_trans (large_prime_qr_master (K := 48) (N_hi := 160000000) (prod0 := 4) (mult_base := 8) (key_extra := 2)
        [3, 7, 11, 13, 17, 19, 23] [29, 31, 37, 41, 43, 47]
        (D_mod25_48.filter (fun d => d % 4 == 1)) (fun _ => 1)
        (by omega) hNhi.le (fun heq => by subst heq; exact ⟨6400000, by norm_num⟩) hb
        (by decide) (by decide) h4b (by decide) (by decide) (by decide)
        (by decide) prime_chain_29 (fun q hq hqb hqn4 hnot _ => by
          have hchk : ∀ n : Fin 29, n.val.Prime → n.val ∈ ([2, 5, 3, 7, 11, 13, 17, 19, 23] : List ℕ) := by decide +kernel
          exact prime_cover_helper _ hq (fun hm => by
            rcases List.mem_cons.mp hm with rfl | hm1
            · exact hqn4 (by decide)
            · rcases List.mem_cons.mp hm1 with rfl | hr
              · exact h5b hqb
              · exact hnot hr) hchk)
        (by decide) (D_mod25_48_nd.filter _) (by simp [h4b] <;> decide +kernel) cert_ib_even4_160M S (hK ▸ hS')
        (fun a ha p hp hbig hpd => by
          have h := hDmem_base 48 hK (Or.inr rfl) a ha p hp (hK ▸ hbig) hpd
          exact List.mem_filter.mpr ⟨(mem_D_mod25_of_div (Or.inr rfl) h.1 h.2.1 h.2.2.1 h.2.2.2.1).2 rfl, by simp [h.2.2.2.2.2 h4b]⟩)
        (fun d hd T p hT hdiv => hfib_base 48 hK (by decide) d (by
          have := (List.mem_filter.mp (List.mem_filter.mp hd).1).2; simp at this; exact this.1.2) T p
          (fun a ha => ⟨(hT a ha).1, (hT a ha).2.1, hK ▸ (hT a ha).2.2⟩) hdiv)) (by decide)
    · refine large_prime_qr_master (K := 48) (N_hi := 160000000) (prod0 := 2) (mult_base := 4) (key_extra := 2)
        [3, 7, 11, 13, 17, 19, 23] [29, 31, 37, 41, 43, 47]
        (D_mod25_48.filter (fun d => d % 2 == 1)) (fun _ => 1)
        (by omega) hNhi.le (fun heq => by subst heq; exact ⟨6400000, by norm_num⟩) hb
        (by decide) (by decide) h2b (by decide) (by decide) (by decide)
        (by decide) prime_chain_29 (fun q hq hqb hqn2 hnot _ => by
          have hchk : ∀ n : Fin 29, n.val.Prime → n.val ∈ ([2, 5, 3, 7, 11, 13, 17, 19, 23] : List ℕ) := by decide +kernel
          exact prime_cover_helper _ hq (fun hm => by
            rcases List.mem_cons.mp hm with rfl | hm1
            · exact hqn2 (by decide)
            · rcases List.mem_cons.mp hm1 with rfl | hr
              · exact h5b hqb
              · exact hnot hr) hchk)
        (by decide) (D_mod25_48_nd.filter _) (by simp [h4b] <;> decide +kernel) cert_ib_even2_160M S (hK ▸ hS')
        (fun a ha p hp hbig hpd => by
          have h := hDmem_base 48 hK (Or.inr rfl) a ha p hp (hK ▸ hbig) hpd
          exact List.mem_filter.mpr ⟨(mem_D_mod25_of_div (Or.inr rfl) h.1 h.2.1 h.2.2.1 h.2.2.2.1).2 rfl, by simp [h.2.2.2.2.1]⟩)
        (fun d hd T p hT hdiv => hfib_base 48 hK (by decide) d (by
          have := (List.mem_filter.mp (List.mem_filter.mp hd).1).2; simp at this; exact this.1.2) T p
          (fun a ha => ⟨(hT a ha).1, (hT a ha).2.1, hK ▸ (hT a ha).2.2⟩) hdiv)


end OMA.P_Erdos848_R1_H2_R1_H1

end Middle848

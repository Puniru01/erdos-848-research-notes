import P848DMiddle62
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
lemma large_any_odd_impl {N K b : ℕ} (S : Finset ℕ) (hNlo : 5000000 < N) (hNhi : N < 160000000)
    (hb : b ∈ Icc 1 N) (h2b : ¬ 2 ∣ b)
    (hS : ∀ a ∈ S, a ∈ Icc 1 N ∧
      (∃ p, p.Prime ∧ N < K * p ∧ p * p ∣ a * b + 1) ∧
      (∀ q, q.Prime → K * q ≤ N → ¬ q * q ∣ a * b + 1)) :
    (N ≤ 10000000 → K = 40 → S.card ≤ 8240) ∧
    (N ≤ 40000000 → K = 40 → S.card ≤ 16480) ∧
    (K = 48 → S.card ≤ 46944) := by
  have hb_pos : 0 < b := (Finset.mem_Icc.mp hb).1
  have hb_le : b ≤ N := (Finset.mem_Icc.mp hb).2
  have h4b : ¬ 4 ∣ b := fun h => h2b (dvd_trans ⟨2, rfl⟩ h)
  have hS' : ∀ a ∈ S, a ∈ Icc 1 N ∧ (∃ p, p.Prime ∧ N < K * p ∧ p * p ∣ b * a + 1) ∧
      (∀ q, q.Prime → K * q ≤ N → ¬ q * q ∣ b * a + 1) := fun a ha => by
    have ⟨h1, h3, h4⟩ := hS a ha; simpa [mul_comm b a] using And.intro h1 (And.intro h3 h4)
  refine ⟨fun h10 hK => ?_, fun h40 hK => ?_, fun hK => ?_⟩
  · refine large_prime_qr_master (K := 40) (N_hi := 10000000) (prod0 := 1) (mult_base := 1) (key_extra := 1)
      [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47] [53, 59, 61, 67]
      D_sqf_40 (fun d => 1 + 40 / (2 * d))
      (by omega) h10 (fun heq => by subst heq; exact ⟨400000, by norm_num⟩) hb
      (by decide) (by decide) (one_dvd b) (by decide) (by decide) (by decide)
      (by decide) prime_chain_53 (fun q hq hqb _ hnot _ => by
        have hchk : ∀ n : Fin 53, n.val.Prime → n.val ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47] : List ℕ) := by decide +kernel
        exact prime_cover_helper _ hq (fun hm => by
          rcases List.mem_cons.mp hm with rfl | hr
          · exact h2b hqb
          · exact hnot hr) hchk)
      (by decide) D_sqf_40_nd (by simp [h4b] <;> decide +kernel) cert_gen_odd_10M S (hK ▸ hS')
      (fun a ha p _ hbig hpd => by
        have hdiv := div_sqfree_and_bound (K := 40) (by omega) (Finset.mem_Icc.mp (hS a ha).1).2 hb_le hbig hpd
          (by simpa [hK, mul_comm b a] using (hS a ha).2.2)
        exact (mem_D_sqf_of_div (Or.inl rfl) hdiv.1 hdiv.2.1 hdiv.2.2.1).1 rfl)
      (fun d hd T p hT hdiv => by
        have hd1 : 0 < d := by have := (List.mem_filter.mp hd).2; simp at this; omega
        simpa using fibre_odd_le (by omega) hb_pos hd1 h2b T p
          (fun a ha => (Finset.mem_Icc.mp (hS a (hT a ha).1).1).2)
          (fun a ha => (hT a ha).2.1) (fun a ha => (hT a ha).2.2) hdiv)
  · refine large_prime_qr_master (K := 40) (N_hi := 40000000) (prod0 := 1) (mult_base := 1) (key_extra := 1)
      [3, 5, 7, 11, 13, 17, 19, 23, 29, 31] [37, 41, 43, 47, 53]
      D_sqf_40 (fun d => 1 + 40 / (2 * d))
      (by omega) h40 (fun heq => by subst heq; exact ⟨1600000, by norm_num⟩) hb
      (by decide) (by decide) (one_dvd b) (by decide) (by decide) (by decide)
      (by decide) prime_chain_37 (fun q hq hqb _ hnot _ => by
        have hchk : ∀ n : Fin 37, n.val.Prime → n.val ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ) := by decide +kernel
        exact prime_cover_helper _ hq (fun hm => by
          rcases List.mem_cons.mp hm with rfl | hr
          · exact h2b hqb
          · exact hnot hr) hchk)
      (by decide) D_sqf_40_nd (by simp [h4b] <;> decide +kernel) cert_gen_odd_40M S (hK ▸ hS')
      (fun a ha p _ hbig hpd => by
        have hdiv := div_sqfree_and_bound (K := 40) (by omega) (Finset.mem_Icc.mp (hS a ha).1).2 hb_le hbig hpd
          (by simpa [hK, mul_comm b a] using (hS a ha).2.2)
        exact (mem_D_sqf_of_div (Or.inl rfl) hdiv.1 hdiv.2.1 hdiv.2.2.1).1 rfl)
      (fun d hd T p hT hdiv => by
        have hd1 : 0 < d := by have := (List.mem_filter.mp hd).2; simp at this; omega
        simpa using fibre_odd_le (by omega) hb_pos hd1 h2b T p
          (fun a ha => (Finset.mem_Icc.mp (hS a (hT a ha).1).1).2)
          (fun a ha => (hT a ha).2.1) (fun a ha => (hT a ha).2.2) hdiv)
  · refine large_prime_qr_master (K := 48) (N_hi := 160000000) (prod0 := 1) (mult_base := 1) (key_extra := 1)
      [3, 5, 7, 11, 13, 17, 19, 23] [29, 31, 37, 41, 43, 47]
      D_sqf_48 (fun d => 1 + 48 / (2 * d))
      (by omega) hNhi.le (fun heq => by subst heq; exact ⟨6400000, by norm_num⟩) hb
      (by decide) (by decide) (one_dvd b) (by decide) (by decide) (by decide)
      (by decide) prime_chain_29 (fun q hq hqb _ hnot _ => by
        have hchk : ∀ n : Fin 29, n.val.Prime → n.val ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23] : List ℕ) := by decide +kernel
        exact prime_cover_helper _ hq (fun hm => by
          rcases List.mem_cons.mp hm with rfl | hr
          · exact h2b hqb
          · exact hnot hr) hchk)
      (by decide) D_sqf_48_nd (by simp [h4b] <;> decide +kernel) cert_gen_odd_160M S (hK ▸ hS')
      (fun a ha p _ hbig hpd => by
        have hdiv := div_sqfree_and_bound (K := 48) (by omega) (Finset.mem_Icc.mp (hS a ha).1).2 hb_le hbig hpd
          (by simpa [hK, mul_comm b a] using (hS a ha).2.2)
        exact (mem_D_sqf_of_div (Or.inr rfl) hdiv.1 hdiv.2.1 hdiv.2.2.1).2 rfl)
      (fun d hd T p hT hdiv => by
        have hd1 : 0 < d := by have := (List.mem_filter.mp hd).2; simp at this; omega
        simpa using fibre_odd_le (by omega) hb_pos hd1 h2b T p
          (fun a ha => (Finset.mem_Icc.mp (hS a (hT a ha).1).1).2)
          (fun a ha => (hT a ha).2.1) (fun a ha => (hT a ha).2.2) hdiv)


end OMA.P_Erdos848_R1_H2_R1_H1

end Middle848

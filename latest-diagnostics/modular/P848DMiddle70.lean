import P848DMiddle69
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
lemma caseII_all_bound (E : VerifiedEngine) {N b : ℕ}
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

import P848DMiddle57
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
lemma diag_large_120_impl {N : ℕ} (S : Finset ℕ) (hNlo : 5000000 < N)
    (hS : ∀ a ∈ S, a ∈ Icc 1 N ∧ (a % 25 ≠ 7 ∧ a % 25 ≠ 18) ∧
      (∃ p, p.Prime ∧ N < 120 * p ∧ p * p ∣ a * a + 1) ∧
      (∀ q, q.Prime → 120 * q ≤ N → ¬ q * q ∣ a * a + 1)) :
    S.card ≤ 3744 := by
  have hbad_pr : ∀ q ∈ diagBadPrimes120, q.Prime ∧ q % 4 = 3 := by
    have hchk : diagBadPrimes120.all (fun q => decide (q.Prime ∧ q % 4 = 3)) = true := by decide +kernel
    intro q hq; exact of_decide_eq_true (List.all_eq_true.mp hchk q hq)
  let pOf (a : ℕ) : ℕ := if h : a ∈ S then Classical.choose (hS a h).2.2.1 else 0
  let dOf (a : ℕ) : ℕ := (a * a + 1) / (pOf a * pOf a)
  have hspec : ∀ a ∈ S, (pOf a).Prime ∧ N < 120 * pOf a ∧ pOf a * pOf a ∣ a * a + 1 ∧
      2 ≤ dOf a ∧ dOf a < 14400 ∧ Squarefree (dOf a) ∧ dOf a * (pOf a) ^ 2 = a * a + 1 := by
    intro a ha
    have hpa : (pOf a).Prime ∧ N < 120 * pOf a ∧ pOf a * pOf a ∣ a * a + 1 := by
      simp only [pOf, ha, ↓reduceDIte]; exact Classical.choose_spec (hS a ha).2.2.1
    have haI := Finset.mem_Icc.mp (hS a ha).1
    have hdiv := div_sqfree_and_bound (N := N) (K := 120) (b := a) (a := a) (p := pOf a)
      (by omega) haI.2 haI.2 hpa.2.1 hpa.2.2 (hS a ha).2.2.2
    dsimp only at hdiv
    have hd2 : 2 ≤ dOf a := by
      by_contra hlt; push Not at hlt
      dsimp only [dOf] at hlt ⊢
      have hd1 : (a * a + 1) / (pOf a * pOf a) = 1 := by omega
      have heq : (pOf a) ^ 2 = a * a + 1 := by have := hdiv.2.2.2; rw [hd1, one_mul] at this; exact this
      have : a < pOf a := by nlinarith
      have : a + 1 ≤ pOf a := by omega
      nlinarith
    have hd_lt : dOf a < 14400 := by
      by_contra hge; push Not at hge
      dsimp only [dOf] at hge ⊢
      have h14400 : (a * a + 1) / (pOf a * pOf a) = 14400 := by omega
      have hsq : Squarefree 14400 := h14400 ▸ hdiv.2.2.1
      have h2 := hsq 2 ⟨3600, by norm_num⟩
      rw [Nat.isUnit_iff] at h2; omega
    exact ⟨hpa.1, hpa.2.1, hpa.2.2, hd2, hd_lt, hdiv.2.2.1, hdiv.2.2.2⟩
  have hadm : ∀ a ∈ S, isDiagAdmissible120 (dOf a) = true := by
    intro a ha
    have ⟨hpr, hbig, _, hd2, hd_lt, hsqf, heq⟩ := hspec a ha
    unfold isDiagAdmissible120
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq, List.all_eq_true, bne_iff_ne, ne_eq]
    refine ⟨⟨⟨⟨hd2, hd_lt⟩, isSqfreeBool_of_sqfree hsqf⟩, ?_⟩, ?_⟩
    · have hp_odd : pOf a % 2 = 1 := Nat.odd_iff.mp (hpr.odd_of_ne_two (by omega))
      have hp2_4 : (pOf a) ^ 2 % 4 = 1 := by
        rw [show pOf a = 2 * (pOf a / 2) + 1 by omega]; ring_nf; omega
      have ha4 : (a * a + 1) % 4 = 1 ∨ (a * a + 1) % 4 = 2 := by
        have h1 : (a * a) % 4 = ((a % 4) * (a % 4)) % 4 := Nat.mul_mod a a 4
        have hlt4 : a % 4 < 4 := Nat.mod_lt a (by decide)
        interval_cases (a % 4) <;> omega
      have hmul : (dOf a * (pOf a) ^ 2) % 4 = ((dOf a % 4) * ((pOf a) ^ 2 % 4)) % 4 := Nat.mul_mod _ _ 4
      rw [heq, hp2_4, mul_one, Nat.mod_mod] at hmul; omega
    · intro q hq hmod0
      have ⟨hqpr, hq3⟩ := hbad_pr q hq
      have hqd : q ∣ dOf a := Nat.dvd_of_mod_eq_zero hmod0
      have hqa : q ∣ a * a + 1 := heq ▸ dvd_mul_of_dvd_left hqd _
      have : Fact q.Prime := ⟨hqpr⟩
      have hsq : IsSquare (-1 : ZMod q) := by
        refine ⟨(a : ZMod q), ?_⟩
        have h0 : ((a * a + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ q).mpr hqa
        push_cast at h0; linear_combination -h0
      exact (ZMod.exists_sq_eq_neg_one_iff (p := q)).mp hsq hq3
  let kOf (a : ℕ) : ℕ :=
    if h : a ∈ S then
      Classical.choose (diag_band_of_eq (by omega) (Finset.mem_Icc.mp (hS a h).1).2
        (hspec a h).2.2.2.1 (by simpa [pow_two] using (hspec a h).2.2.2.2.2.2) (hspec a h).2.1)
    else 0
  have hk_spec : ∀ a ∈ S, kOf a < diagBands120 (dOf a) ∧
      2 ^ (kOf a) * N < 120 * pOf a ∧ 120 * pOf a ≤ 2 ^ (kOf a + 1) * N := by
    intro a ha
    simp only [kOf, ha, ↓reduceDIte]
    exact Classical.choose_spec (diag_band_of_eq (by omega) (Finset.mem_Icc.mp (hS a ha).1).2
      (hspec a ha).2.2.2.1 (by simpa [pow_two] using (hspec a ha).2.2.2.2.2.2) (hspec a ha).2.1)
  have hcard_helper : ∀ (L : List ℕ), L.Nodup → (∀ a ∈ S, dOf a ∈ L) → S.card ≤ (L.map diagBands120).sum := by
    intro L hnd hmemL
    let Target := L.toFinset.sigma (fun d => Finset.range (diagBands120 d))
    have hinj : Set.InjOn (fun a => (⟨dOf a, kOf a⟩ : Sigma fun _ => ℕ)) (S : Set ℕ) := by
      intro x hx y hy heq_pair
      have hd_eq : dOf x = dOf y := congrArg Sigma.fst heq_pair
      have hk_eq : kOf x = kOf y := eq_of_heq (Sigma.mk.inj heq_pair).2
      have ⟨_, h1x, h2x⟩ := hk_spec x hx
      have ⟨_, h1y, h2y⟩ := hk_spec y hy
      rw [hk_eq] at h1x h2x
      have hpx_eq := (hspec x hx).2.2.2.2.2.2
      have hpy_eq := (hspec y hy).2.2.2.2.2.2
      have hpx2 : 2 ≤ pOf x := (hspec x hx).1.two_le
      have hpy2 : 2 ≤ pOf y := (hspec y hy).1.two_le
      have hp_eq : pOf x = pOf y := by
        rcases lt_trichotomy (pOf x) (pOf y) with hlt | heq | hgt
        · exfalso
          have hle : pOf y ≤ 2 * pOf x := by
            have h2y' : 120 * pOf y ≤ 2 * (2 ^ kOf y * N) := by rw [pow_succ', mul_assoc] at h2y; exact h2y
            omega
          exact diagonal_gap hpx2 hlt hle (by simpa [pow_two] using hpx_eq.symm)
            (by rw [hd_eq]; simpa [pow_two] using hpy_eq.symm)
        · exact heq
        · exfalso
          have hle : pOf x ≤ 2 * pOf y := by
            have h2x' : 120 * pOf x ≤ 2 * (2 ^ kOf y * N) := by rw [pow_succ', mul_assoc] at h2x; exact h2x
            omega
          exact diagonal_gap hpy2 hgt hle (by simpa [pow_two] using hpy_eq.symm)
            (by rw [← hd_eq]; simpa [pow_two] using hpx_eq.symm)
      rw [hd_eq, hp_eq] at hpx_eq
      have : x * x = y * y := by omega
      nlinarith
    have hmaps : Set.MapsTo (fun a => (⟨dOf a, kOf a⟩ : Sigma fun _ => ℕ)) (S : Set ℕ) (Target : Set (Sigma fun _ => ℕ)) := by
      intro a ha
      exact Finset.mem_sigma.mpr ⟨List.mem_toFinset.mpr (hmemL a ha), Finset.mem_range.mpr (hk_spec a ha).1⟩
    have hcard1 : S.card ≤ Target.card := Finset.card_le_card_of_injOn _ hmaps hinj
    have hTarget : Target.card = (L.map diagBands120).sum := by
      rw [Finset.card_sigma]; simp only [Finset.card_range]
      exact List.sum_toFinset diagBands120 hnd
    omega
  refine (hcard_helper ((List.range 14400).filter isDiagAdmissible120) ((List.nodup_range (n := 14400)).filter _) ?_).trans
    diag_weight_120_le
  intro a ha
  exact List.mem_filter.mpr ⟨List.mem_range.mpr (hspec a ha).2.2.2.2.1, hadm a ha⟩


end OMA.P_Erdos848_R1_H2_R1_H1

end Middle848

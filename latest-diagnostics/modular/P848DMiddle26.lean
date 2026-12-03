import P848DMiddle25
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
def checkQRTree (N_hi : ℕ) (tailList : List ℕ) (w : ℕ → ℕ) (mult bound : ℕ) :
    List ℕ → ℕ → ℕ → List ℕ → Bool
  | [], prod, k_cnt, D =>
    let t := maxTailOfList tailList (N_hi / prod)
    decide (mult * 2 ^ (k_cnt + t) * (D.map w).sum ≤ bound)
  | q :: qs, prod, k_cnt, D =>
    checkQRTree N_hi tailList w mult bound qs prod k_cnt D &&
    (if prod * q < N_hi then
      checkQRTree N_hi tailList w mult bound qs (prod * q) (k_cnt + 1) (D.filter (isQRBool q))
    else true)

lemma checkQRTree_cons_true (N_hi : ℕ) (tailList : List ℕ) (w : ℕ → ℕ)
    (mult bound q prod k : ℕ) (qs D : List ℕ)
    (left : checkQRTree N_hi tailList w mult bound qs prod k D = true)
    (right : prod * q < N_hi →
      checkQRTree N_hi tailList w mult bound qs (prod*q) (k+1) (D.filter (isQRBool q)) = true) :
    checkQRTree N_hi tailList w mult bound (q::qs) prod k D = true := by
  rw [checkQRTree, left]
  simp only [Bool.true_and]
  split_ifs with h
  · exact right h
  · rfl


lemma qrTree_sound (N_hi : ℕ) (tailList : List ℕ) (w : ℕ → ℕ) (mult bound : ℕ)
    (b : ℕ) (hb_pos : 0 < b) (hb_le : b ≤ N_hi) (hN_ne : b = N_hi → 25 ∣ b)
    (qs : List ℕ) (prod k_cnt : ℕ) (D : List ℕ)
    (hqs_pr : ∀ q ∈ qs, q.Prime) (hqs_nd : qs.Nodup)
    (hprod_dvd : prod ∣ b) (hprod_pos : 0 < prod) (hprod_no25 : ¬ 25 ∣ prod)
    (hdisj : ∀ q ∈ qs, ¬ q ∣ prod)
    (hcheck : checkQRTree N_hi tailList w mult bound qs prod k_cnt D = true) :
    let S := (qs.filter (fun q => decide (q ∣ b))).toFinset
    let D' := D.filter (fun d => qs.all (fun q => !(decide (q ∣ b)) || isQRBool q d))
    let t := maxTailOfList tailList (N_hi / (prod * ∏ q ∈ S, q))
    mult * 2 ^ (k_cnt + S.card + t) * (D'.map w).sum ≤ bound := by
  induction qs generalizing prod k_cnt D with
  | nil =>
    simp only [checkQRTree, decide_eq_true_eq] at hcheck
    simpa [List.filter_nil, Finset.prod_empty, mul_one] using hcheck
  | cons q qs ih =>
    simp only [checkQRTree, Bool.and_eq_true] at hcheck
    have hq_pr : q.Prime := hqs_pr q (List.mem_cons_self ..)
    have hqs_pr' : ∀ r ∈ qs, r.Prime := fun r hr => hqs_pr r (List.mem_cons_of_mem q hr)
    have ⟨hq_not_mem, hqs_nd'⟩ := List.nodup_cons.mp hqs_nd
    have hdisj' : ∀ r ∈ qs, ¬ r ∣ prod := fun r hr => hdisj r (List.mem_cons_of_mem q hr)
    by_cases hqb : q ∣ b
    · have hcop : Nat.Coprime prod q := (Nat.Prime.coprime_iff_not_dvd hq_pr).mpr (hdisj q (List.mem_cons_self ..)) |>.symm
      have hprodq_dvd : prod * q ∣ b := hcop.mul_dvd_of_dvd_of_dvd hprod_dvd hqb
      have hprodq_no25 : ¬ 25 ∣ prod * q := by
        intro h25
        by_cases hq5 : q = 5
        · subst hq5
          have h5p : 5 ∣ prod := by
            have : 5 * 5 ∣ prod * 5 := h25
            exact (Nat.mul_dvd_mul_iff_right (by decide)).mp this
          exact hdisj 5 (List.mem_cons_self ..) h5p
        · have hcop25 : Nat.Coprime 25 q := by
            rw [show (25 : ℕ) = 5 ^ 2 by decide]
            exact (Nat.prime_five.coprime_iff_not_dvd.mpr fun h => by
              rcases hq_pr.eq_one_or_self_of_dvd 5 h with h1 | h5 <;> omega).pow_left 2
          exact hprod_no25 (hcop25.dvd_of_dvd_mul_right h25)
      have hprodq_lt : prod * q < N_hi := by
        have hle := Nat.le_of_dvd hb_pos hprodq_dvd
        by_cases hbeq : b = N_hi
        · have hne : prod * q ≠ b := fun heq => hprodq_no25 (heq ▸ hN_ne hbeq)
          omega
        · omega
      have hcheck2 : checkQRTree N_hi tailList w mult bound qs (prod * q) (k_cnt + 1) (D.filter (isQRBool q)) = true := by
        simpa [hprodq_lt] using hcheck.2
      have hdisj_q : ∀ r ∈ qs, ¬ r ∣ prod * q := by
        intro r hr hdvd
        rcases (hqs_pr' r hr).dvd_mul.mp hdvd with h1 | h2
        · exact hdisj' r hr h1
        · rcases hq_pr.eq_one_or_self_of_dvd r h2 with h1 | hself
          · exact (hqs_pr' r hr).ne_one h1
          · exact hq_not_mem (hself ▸ hr)
      have hrec := ih (prod * q) (k_cnt + 1) (D.filter (isQRBool q)) hqs_pr' hqs_nd' hprodq_dvd
        (Nat.mul_pos hprod_pos hq_pr.pos) hprodq_no25 hdisj_q hcheck2
      dsimp only at hrec ⊢
      have hS_eq : ((q :: qs).filter (fun r => decide (r ∣ b))).toFinset =
          insert q (qs.filter (fun r => decide (r ∣ b))).toFinset := by
        ext r; simp [hqb]
      have hq_not_in : q ∉ (qs.filter (fun r => decide (r ∣ b))).toFinset := by
        simp [hq_not_mem]
      have hcard_eq : k_cnt + ((q :: qs).filter (fun r => decide (r ∣ b))).toFinset.card =
          (k_cnt + 1) + (qs.filter (fun r => decide (r ∣ b))).toFinset.card := by
        rw [hS_eq, Finset.card_insert_of_notMem hq_not_in]; omega
      have hprod_eq : prod * ∏ r ∈ ((q :: qs).filter (fun r => decide (r ∣ b))).toFinset, r =
          (prod * q) * ∏ r ∈ (qs.filter (fun r => decide (r ∣ b))).toFinset, r := by
        rw [hS_eq, Finset.prod_insert hq_not_in]; ring
      have hD_eq : D.filter (fun d => (q :: qs).all (fun r => !(decide (r ∣ b)) || isQRBool r d)) =
          (D.filter (isQRBool q)).filter (fun d => qs.all (fun r => !(decide (r ∣ b)) || isQRBool r d)) := by
        rw [List.filter_filter]
        apply List.filter_congr
        intro d _
        simp [hqb, Bool.and_comm]
      rw [hcard_eq, hprod_eq, hD_eq]
      exact hrec
    · have hrec := ih prod k_cnt D hqs_pr' hqs_nd' hprod_dvd hprod_pos hprod_no25 hdisj' hcheck.1
      dsimp only at hrec ⊢
      have hS_eq : ((q :: qs).filter (fun r => decide (r ∣ b))).toFinset =
          (qs.filter (fun r => decide (r ∣ b))).toFinset := by
        ext r; simp [hqb]
      have hD_eq : D.filter (fun d => (q :: qs).all (fun r => !(decide (r ∣ b)) || isQRBool r d)) =
          D.filter (fun d => qs.all (fun r => !(decide (r ∣ b)) || isQRBool r d)) := by
        apply List.filter_congr
        intro d _
        simp [hqb]
      rw [hS_eq, hD_eq]
      exact hrec

lemma diag_single_root_of_gt_sqrt {N p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hgt : 2 * N < p * p) :
    ((Finset.Icc 1 N).filter (fun a => p * p ∣ a * a + 1)).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro a ha b hb
  have haI := Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1
  have hbI := Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1
  have had := (Finset.mem_filter.mp ha).2
  have hbd := (Finset.mem_filter.mp hb).2
  by_contra hne
  suffices ∀ x y, 1 ≤ x → x < y → y ≤ N → p * p ∣ x * x + 1 → p * p ∣ y * y + 1 → False by
    rcases lt_or_gt_of_ne hne with h | h
    · exact this a b haI.1 h hbI.2 had hbd
    · exact this b a hbI.1 h haI.2 hbd had
  intro x y hx hxy hy hxd hyd
  have hsub : p * p ∣ (y - x) * (y + x) := by
    have hxy2 : x * x + 1 ≤ y * y + 1 := by nlinarith
    have heq : (y * y + 1) - (x * x + 1) = (y - x) * (y + x) := by
      zify [hxy.le, hxy2]; ring
    rw [← heq]
    exact Nat.dvd_sub hyd hxd
  have h1 : ¬ p * p ∣ y - x := fun h => by
    have := Nat.le_of_dvd (by omega) h; omega
  have h2 : ¬ p * p ∣ y + x := fun h => by
    have := Nat.le_of_dvd (by omega) h; omega
  have hp_sub : p ∣ y - x := by
    by_contra hns
    have hcop : Nat.Coprime (p * p) (y - x) := by
      rw [← pow_two]; exact ((Nat.Prime.coprime_iff_not_dvd hp).mpr hns).pow_left 2
    exact h2 (hcop.dvd_of_dvd_mul_left hsub)
  have hp_add : p ∣ y + x := by
    by_contra hna
    have hcop : Nat.Coprime (p * p) (y + x) := by
      rw [← pow_two]; exact ((Nat.Prime.coprime_iff_not_dvd hp).mpr hna).pow_left 2
    exact h1 (hcop.dvd_of_dvd_mul_right hsub)
  have hp2y : p ∣ 2 * y := by
    have : (y - x) + (y + x) = 2 * y := by omega
    rw [← this]; exact dvd_add hp_sub hp_add
  have hpy : p ∣ y := (hp.dvd_mul.mp hp2y).resolve_left (fun h => by
    rcases Nat.prime_two.eq_one_or_self_of_dvd p h with h1' | h2'
    · exact hp.ne_one h1'
    · exact hp2 h2')
  have hp1 : p ∣ 1 := (Nat.dvd_add_right (dvd_mul_of_dvd_left hpy y)).mp (dvd_trans (dvd_mul_left p p) hyd)
  exact hp.one_lt.ne' (Nat.dvd_one.mp hp1)

lemma diagonal_gap {d a b p q : ℕ} (hp : 2 ≤ p) (hlt : p < q) (hle : q ≤ 2 * p)
    (ha : a * a + 1 = d * (p * p)) (hb : b * b + 1 = d * (q * q)) : False := by
  have hd : 1 ≤ d := by
    by_contra h0; push Not at h0
    have : d = 0 := by omega
    rw [this, zero_mul] at ha; omega
  have hd2 : 2 ≤ d := by
    by_contra hd1
    have : d = 1 := by omega
    rw [this, one_mul] at ha
    have : a < p := by nlinarith
    have : a + 1 ≤ p := by omega
    nlinarith
  have hab : a < b := by
    by_contra hba; push Not at hba
    have h1 : b * b ≤ a * a := Nat.mul_le_mul hba hba
    have h2 : p * p < q * q := Nat.mul_lt_mul'' hlt hlt
    nlinarith
  have hdiffZ : ((b : ℤ) * (p : ℤ) - (a : ℤ) * (q : ℤ)) * ((b : ℤ) * (p : ℤ) + (a : ℤ) * (q : ℤ)) =
      (q : ℤ) ^ 2 - (p : ℤ) ^ 2 := by
    have haZ : (a : ℤ) ^ 2 + 1 = (d : ℤ) * (p : ℤ) ^ 2 := by simp only [pow_two]; exact_mod_cast ha
    have hbZ : (b : ℤ) ^ 2 + 1 = (d : ℤ) * (q : ℤ) ^ 2 := by simp only [pow_two]; exact_mod_cast hb
    linear_combination (p : ℤ) ^ 2 * hbZ - (q : ℤ) ^ 2 * haZ
  have hpos_rhs : (0 : ℤ) < (q : ℤ) ^ 2 - (p : ℤ) ^ 2 := by nlinarith
  have hpos_sum : (0 : ℤ) < (b : ℤ) * (p : ℤ) + (a : ℤ) * (q : ℤ) := by
    have : 1 ≤ b := by omega
    nlinarith
  have hpos_sub : (1 : ℤ) ≤ (b : ℤ) * (p : ℤ) - (a : ℤ) * (q : ℤ) := by
    have hgt0 : (0 : ℤ) < (b : ℤ) * (p : ℤ) - (a : ℤ) * (q : ℤ) := by nlinarith
    omega
  have hsum_le : (b : ℤ) * (p : ℤ) + (a : ℤ) * (q : ℤ) ≤ (q : ℤ) ^ 2 - (p : ℤ) ^ 2 := by nlinarith
  have hap : p < a := by nlinarith
  have hbq : q < b := by nlinarith
  nlinarith


end OMA.P_Erdos848_R1_H2_R1_H1

end Middle848

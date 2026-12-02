import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Order.Interval.Finset.Nat

namespace Middle848

open scoped BigOperators Finset Nat.Prime

namespace OMA.P_Erdos848_R1_H2_R1_H1

open Finset

def smallPrimes181 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73,
   79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163,
   167, 173, 179, 181]

def isPrimeCand32k (n : ℕ) : Bool :=
  if n < 2 then false
  else if n ≤ 181 then smallPrimes181.contains n
  else smallPrimes181.all (fun q => n % q != 0)

lemma smallPrimes181_bounds {q : ℕ} (hq : q ∈ smallPrimes181) : 2 ≤ q ∧ q ≤ 181 := by
  have hchk : smallPrimes181.all (fun x => decide (2 ≤ x ∧ x ≤ 181)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp hchk q hq)

lemma prime_imp_isPrimeCand32k {p : ℕ} (hp : p.Prime) : isPrimeCand32k p = true := by
  unfold isPrimeCand32k
  have hp2 : ¬ p < 2 := Nat.not_lt.mpr hp.two_le
  rw [if_neg hp2]
  split_ifs with h181
  · have hchk : ∀ n : Fin 182, n.val.Prime → smallPrimes181.contains n.val = true := by decide +kernel
    exact hchk ⟨p, by omega⟩ hp
  · rw [List.all_eq_true]
    intro q hq
    have ⟨hq2, hq181⟩ := smallPrimes181_bounds hq
    simp only [bne_iff_ne, ne_eq]
    intro hmod
    have hd : q ∣ p := Nat.dvd_of_mod_eq_zero hmod
    rcases hp.eq_one_or_self_of_dvd q hd with h1 | hself <;> omega

lemma isPrimeCand32k_imp_prime {n : ℕ} (hn : n ≤ 32760) (hc : isPrimeCand32k n = true) :
    n.Prime := by
  unfold isPrimeCand32k at hc
  by_cases h2 : n < 2
  · simp [h2] at hc
  · rw [if_neg h2] at hc
    by_cases h181 : n ≤ 181
    · rw [if_pos h181] at hc
      have hchk : ∀ m : Fin 182, smallPrimes181.contains m.val = true → m.val.Prime := by decide +kernel
      exact hchk ⟨n, by omega⟩ hc
    · rw [if_neg h181] at hc
      by_contra hnp
      have hsq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
      have hm181 : n.minFac ≤ 181 := by nlinarith
      have hmp : n.minFac.Prime := Nat.minFac_prime (by omega)
      have hchk : ∀ q : Fin 182, q.val.Prime → q.val ∈ smallPrimes181 := by decide +kernel
      have hmem : n.minFac ∈ smallPrimes181 := hchk ⟨n.minFac, by omega⟩ hmp
      have hne := List.all_eq_true.mp hc n.minFac hmem
      simp only [bne_iff_ne, ne_eq] at hne
      exact hne (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n))

def log2Quarter (n : ℕ) : ℕ :=
  if n < 2 then 0
  else
    let k := Nat.log2 n
    let n4 := n * n * n * n
    let base := 2 ^ (4 * k)
    if base * 8 ≤ n4 then 4 * k + 3
    else if base * 4 ≤ n4 then 4 * k + 2
    else if base * 2 ≤ n4 then 4 * k + 1
    else 4 * k

lemma two_pow_log2Quarter_le {n : ℕ} (hn : 2 ≤ n) : 2 ^ log2Quarter n ≤ n ^ 4 := by
  unfold log2Quarter
  have hnot : ¬ n < 2 := by omega
  rw [if_neg hnot]
  dsimp only
  have hn4 : n * n * n * n = n ^ 4 := by ring
  rw [hn4]
  split_ifs with h3 h2 h1
  · calc 2 ^ (4 * Nat.log2 n + 3) = 2 ^ (4 * Nat.log2 n) * 8 := by rw [pow_add]; norm_num
      _ ≤ n ^ 4 := h3
  · calc 2 ^ (4 * Nat.log2 n + 2) = 2 ^ (4 * Nat.log2 n) * 4 := by rw [pow_add]; norm_num
      _ ≤ n ^ 4 := h2
  · calc 2 ^ (4 * Nat.log2 n + 1) = 2 ^ (4 * Nat.log2 n) * 2 := by rw [pow_add]; norm_num
      _ ≤ n ^ 4 := h1
  · have hbase : 2 ^ Nat.log2 n ≤ n := Nat.log2_self_le (by omega)
    calc 2 ^ (4 * Nat.log2 n) = (2 ^ Nat.log2 n) ^ 4 := by rw [mul_comm, pow_mul]
      _ ≤ n ^ 4 := Nat.pow_le_pow_left hbase 4

def statsStep (n : ℕ) : ℕ × ℕ × ℕ :=
  if isPrimeCand32k n then
    (1, if n % 4 == 1 then 1 else 0, if n ≤ 32760 then log2Quarter n else 0)
  else (0, 0, 0)

def add3 (a b : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2)

def statsPow2 : ℕ → ℕ → ℕ × ℕ × ℕ
  | 0, start => statsStep start
  | k + 1, start => add3 (statsPow2 k start) (statsPow2 k (start + 2 ^ k))

lemma statsPow2_eq_sums (k start : ℕ) :
    (statsPow2 k start).1 = ∑ x ∈ Finset.Ico start (start + 2 ^ k), (statsStep x).1 ∧
    (statsPow2 k start).2.1 = ∑ x ∈ Finset.Ico start (start + 2 ^ k), (statsStep x).2.1 ∧
    (statsPow2 k start).2.2 = ∑ x ∈ Finset.Ico start (start + 2 ^ k), (statsStep x).2.2 := by
  induction k generalizing start with
  | zero =>
    have hIco : Finset.Ico start (start + 2 ^ 0) = {start} := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_singleton, pow_zero]; omega
    rw [hIco]; simp [statsPow2]
  | succ k ih =>
    have h1 := ih start
    have h2 := ih (start + 2 ^ k)
    have hsplit : Finset.Ico start (start + 2 ^ (k + 1)) =
        Finset.Ico start (start + 2 ^ k) ∪ Finset.Ico (start + 2 ^ k) (start + 2 ^ k + 2 ^ k) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_union, pow_succ]; omega
    have hdisj : Disjoint (Finset.Ico start (start + 2 ^ k))
        (Finset.Ico (start + 2 ^ k) (start + 2 ^ k + 2 ^ k)) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [Finset.mem_Ico] at hx1 hx2; omega
    rw [hsplit, Finset.sum_union hdisj, Finset.sum_union hdisj, Finset.sum_union hdisj]
    simp only [statsPow2, add3, h1.1, h1.2.1, h1.2.2, h2.1, h2.2.1, h2.2.2, and_self]

lemma stats_p12_0 : statsPow2 12 0 = (564, 276, 22953) := by decide +kernel
lemma stats_p12_1 : statsPow2 12 4096 = (464, 233, 23059) := by decide +kernel
lemma stats_p12_2 : statsPow2 12 8192 = (441, 215, 23276) := by decide +kernel
lemma stats_p12_3 : statsPow2 12 12288 = (431, 217, 23545) := by decide +kernel
lemma stats_p12_4 : statsPow2 12 16384 = (412, 210, 23173) := by decide +kernel
lemma stats_p12_5 : statsPow2 12 20480 = (413, 204, 23681) := by decide +kernel
lemma stats_p12_6 : statsPow2 12 24576 = (399, 199, 23256) := by decide +kernel
lemma stats_p12_7 : statsPow2 12 28672 = (388, 192, 22892) := by decide +kernel

lemma stats_p13_0 : statsPow2 13 0 = (1028, 509, 46012) := by
  rw [statsPow2, show (0 : ℕ) + 2 ^ 12 = 4096 by decide, stats_p12_0, stats_p12_1]; rfl

lemma stats_p14_0 : statsPow2 14 0 = (1900, 941, 92833) := by
  have h13_1 : statsPow2 13 8192 = (872, 432, 46821) := by
    rw [statsPow2, show (8192 : ℕ) + 2 ^ 12 = 12288 by decide, stats_p12_2, stats_p12_3]; rfl
  rw [statsPow2, show (0 : ℕ) + 2 ^ 13 = 8192 by decide, stats_p13_0, h13_1]; rfl

lemma stats_p15_0 : statsPow2 15 0 = (3512, 1746, 185835) := by
  have h13_2 : statsPow2 13 16384 = (825, 414, 46854) := by
    rw [statsPow2, show (16384 : ℕ) + 2 ^ 12 = 20480 by decide, stats_p12_4, stats_p12_5]; rfl
  have h13_3 : statsPow2 13 24576 = (787, 391, 46148) := by
    rw [statsPow2, show (24576 : ℕ) + 2 ^ 12 = 28672 by decide, stats_p12_6, stats_p12_7]; rfl
  have h14_1 : statsPow2 14 16384 = (1612, 805, 93002) := by
    rw [statsPow2, show (16384 : ℕ) + 2 ^ 13 = 24576 by decide, h13_2, h13_3]; rfl
  rw [statsPow2, show (0 : ℕ) + 2 ^ 14 = 16384 by decide, stats_p14_0, h14_1]; rfl

lemma not_prime_even_gt2 {M : ℕ} (h2 : 2 ∣ M) (hgt : 2 < M) : ¬ M.Prime := by
  intro h; rcases h.eq_one_or_self_of_dvd 2 h2 with h1 | h2' <;> omega

lemma primesLE_le_of_sum {M B : ℕ} (hM : ¬ M.Prime)
    (hsum : ∑ x ∈ Finset.Ico 0 M, (statsStep x).1 = B) :
    (Nat.primesLE M).card ≤ B := by
  calc (Nat.primesLE M).card
      = ∑ _p ∈ Nat.primesLE M, 1 := Finset.card_eq_sum_ones _
    _ ≤ ∑ p ∈ Nat.primesLE M, (statsStep p).1 := by
        apply Finset.sum_le_sum; intro p hp
        simp [statsStep, prime_imp_isPrimeCand32k (Nat.mem_primesLE.mp hp).2]
    _ ≤ ∑ x ∈ Finset.Ico 0 M, (statsStep x).1 := by
        apply Finset.sum_le_sum_of_subset; intro p hp
        have ⟨hle, hpr⟩ := Nat.mem_primesLE.mp hp
        have hne : p ≠ M := fun h => hM (h ▸ hpr)
        exact Finset.mem_Ico.mpr ⟨Nat.zero_le _, by omega⟩
    _ = B := hsum

lemma primesLE_mod4_le_of_sum {M B : ℕ} (hM : ¬ M.Prime)
    (hsum : ∑ x ∈ Finset.Ico 0 M, (statsStep x).2.1 = B) :
    ((Nat.primesLE M).filter (fun p => p % 4 = 1)).card ≤ B := by
  calc ((Nat.primesLE M).filter (fun p => p % 4 = 1)).card
      = ∑ _p ∈ (Nat.primesLE M).filter (fun p => p % 4 = 1), 1 := Finset.card_eq_sum_ones _
    _ ≤ ∑ p ∈ (Nat.primesLE M).filter (fun p => p % 4 = 1), (statsStep p).2.1 := by
        apply Finset.sum_le_sum; intro p hp
        have ⟨hm, h4⟩ := Finset.mem_filter.mp hp
        simp [statsStep, prime_imp_isPrimeCand32k (Nat.mem_primesLE.mp hm).2, h4]
    _ ≤ ∑ x ∈ Finset.Ico 0 M, (statsStep x).2.1 := by
        apply Finset.sum_le_sum_of_subset; intro p hp
        have ⟨hle, hpr⟩ := Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1
        have hne : p ≠ M := fun h => hM (h ▸ hpr)
        exact Finset.mem_Ico.mpr ⟨Nat.zero_le _, by omega⟩
    _ = B := hsum

lemma primesLE_3162_le : (Nat.primesLE 3162).card ≤ 446 := by
  have hchk : (List.range 3162).countP isPrimeCand32k ≤ 446 := by decide +kernel
  have hsub : Nat.primesLE 3162 ⊆ ((List.range 3162).filter isPrimeCand32k).toFinset := fun p hp => by
    have ⟨hle, hpr⟩ := Nat.mem_primesLE.mp hp
    have hne : p ≠ 3162 := fun h => not_prime_even_gt2 ⟨1581, by norm_num⟩ (by norm_num) (h ▸ hpr)
    exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), prime_imp_isPrimeCand32k hpr⟩)
  calc (Nat.primesLE 3162).card
      ≤ (((List.range 3162).filter isPrimeCand32k).toFinset).card := Finset.card_le_card hsub
    _ ≤ ((List.range 3162).filter isPrimeCand32k).length := List.toFinset_card_le _
    _ = (List.range 3162).countP isPrimeCand32k := (List.countP_eq_length_filter ..).symm
    _ ≤ 446 := hchk

lemma primesLE_4096_le : (Nat.primesLE 4096).card ≤ 564 := by
  apply primesLE_le_of_sum (not_prime_even_gt2 ⟨2048, by norm_num⟩ (by norm_num))
  have h := (statsPow2_eq_sums 12 0).1; rw [stats_p12_0] at h
  have h0 : (0 : ℕ) + 2 ^ 12 = 4096 := by norm_num
  rw [h0] at h; exact h.symm

lemma primesLE_8192_le : (Nat.primesLE 8192).card ≤ 1028 := by
  apply primesLE_le_of_sum (not_prime_even_gt2 ⟨4096, by norm_num⟩ (by norm_num))
  have h := (statsPow2_eq_sums 13 0).1; rw [stats_p13_0] at h
  have h0 : (0 : ℕ) + 2 ^ 13 = 8192 := by norm_num
  rw [h0] at h; exact h.symm

lemma primesLE_16384_le : (Nat.primesLE 16384).card ≤ 1900 := by
  apply primesLE_le_of_sum (not_prime_even_gt2 ⟨8192, by norm_num⟩ (by norm_num))
  have h := (statsPow2_eq_sums 14 0).1; rw [stats_p14_0] at h
  have h0 : (0 : ℕ) + 2 ^ 14 = 16384 := by norm_num
  rw [h0] at h; exact h.symm

lemma primesLE_32768_le : (Nat.primesLE 32768).card ≤ 3512 := by
  apply primesLE_le_of_sum (not_prime_even_gt2 ⟨16384, by norm_num⟩ (by norm_num))
  have h := (statsPow2_eq_sums 15 0).1; rw [stats_p15_0] at h
  have h0 : (0 : ℕ) + 2 ^ 15 = 32768 := by norm_num
  rw [h0] at h; exact h.symm

lemma primesLE_4096_mod4_le : ((Nat.primesLE 4096).filter (fun p => p % 4 = 1)).card ≤ 276 := by
  apply primesLE_mod4_le_of_sum (not_prime_even_gt2 ⟨2048, by norm_num⟩ (by norm_num))
  have h := (statsPow2_eq_sums 12 0).2.1; rw [stats_p12_0] at h
  have h0 : (0 : ℕ) + 2 ^ 12 = 4096 := by norm_num
  rw [h0] at h; exact h.symm

lemma primesLE_8192_mod4_le : ((Nat.primesLE 8192).filter (fun p => p % 4 = 1)).card ≤ 509 := by
  apply primesLE_mod4_le_of_sum (not_prime_even_gt2 ⟨4096, by norm_num⟩ (by norm_num))
  have h := (statsPow2_eq_sums 13 0).2.1; rw [stats_p13_0] at h
  have h0 : (0 : ℕ) + 2 ^ 13 = 8192 := by norm_num
  rw [h0] at h; exact h.symm

lemma primesLE_16384_mod4_le : ((Nat.primesLE 16384).filter (fun p => p % 4 = 1)).card ≤ 941 := by
  apply primesLE_mod4_le_of_sum (not_prime_even_gt2 ⟨8192, by norm_num⟩ (by norm_num))
  have h := (statsPow2_eq_sums 14 0).2.1; rw [stats_p14_0] at h
  have h0 : (0 : ℕ) + 2 ^ 14 = 16384 := by norm_num
  rw [h0] at h; exact h.symm

lemma primesLE_32768_mod4_le : ((Nat.primesLE 32768).filter (fun p => p % 4 = 1)).card ≤ 1746 := by
  apply primesLE_mod4_le_of_sum (not_prime_even_gt2 ⟨16384, by norm_num⟩ (by norm_num))
  have h := (statsPow2_eq_sums 15 0).2.1; rw [stats_p15_0] at h
  have h0 : (0 : ℕ) + 2 ^ 15 = 32768 := by norm_num
  rw [h0] at h; exact h.symm


end OMA.P_Erdos848_R1_H2_R1_H1
end Middle848

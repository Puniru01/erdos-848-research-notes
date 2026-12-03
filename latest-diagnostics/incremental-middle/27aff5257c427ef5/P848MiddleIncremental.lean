import P848DBase

namespace Middle848

open scoped BigOperators Finset Nat.Prime

namespace OMA.P_Erdos848_R1_H2_R1_H1

open Finset

private def smallPrimes181 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73,
   79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163,
   167, 173, 179, 181]

private def isPrimeCand32k (n : ℕ) : Bool :=
  if n < 2 then false
  else if n ≤ 181 then smallPrimes181.contains n
  else smallPrimes181.all (fun q => n % q != 0)

private lemma smallPrimes181_bounds {q : ℕ} (hq : q ∈ smallPrimes181) : 2 ≤ q ∧ q ≤ 181 := by
  have hchk : smallPrimes181.all (fun x => decide (2 ≤ x ∧ x ≤ 181)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp hchk q hq)

private lemma prime_imp_isPrimeCand32k {p : ℕ} (hp : p.Prime) : isPrimeCand32k p = true := by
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

private lemma isPrimeCand32k_imp_prime {n : ℕ} (hn : n ≤ 32760) (hc : isPrimeCand32k n = true) :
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

private def log2Quarter (n : ℕ) : ℕ :=
  if n < 2 then 0
  else
    let k := Nat.log2 n
    let n4 := n * n * n * n
    let base := 2 ^ (4 * k)
    if base * 8 ≤ n4 then 4 * k + 3
    else if base * 4 ≤ n4 then 4 * k + 2
    else if base * 2 ≤ n4 then 4 * k + 1
    else 4 * k

private lemma two_pow_log2Quarter_le {n : ℕ} (hn : 2 ≤ n) : 2 ^ log2Quarter n ≤ n ^ 4 := by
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

private def statsStep (n : ℕ) : ℕ × ℕ × ℕ :=
  if isPrimeCand32k n then
    (1, if n % 4 == 1 then 1 else 0, if n ≤ 32760 then log2Quarter n else 0)
  else (0, 0, 0)

private def add3 (a b : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2)

private def statsPow2 : ℕ → ℕ → ℕ × ℕ × ℕ
  | 0, start => statsStep start
  | k + 1, start => add3 (statsPow2 k start) (statsPow2 k (start + 2 ^ k))

private lemma statsPow2_eq_sums (k start : ℕ) :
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

private lemma stats_p12_0 : statsPow2 12 0 = (564, 276, 22953) := by decide +kernel
private lemma stats_p12_1 : statsPow2 12 4096 = (464, 233, 23059) := by decide +kernel
private lemma stats_p12_2 : statsPow2 12 8192 = (441, 215, 23276) := by decide +kernel
private lemma stats_p12_3 : statsPow2 12 12288 = (431, 217, 23545) := by decide +kernel
private lemma stats_p12_4 : statsPow2 12 16384 = (412, 210, 23173) := by decide +kernel
private lemma stats_p12_5 : statsPow2 12 20480 = (413, 204, 23681) := by decide +kernel
private lemma stats_p12_6 : statsPow2 12 24576 = (399, 199, 23256) := by decide +kernel
private lemma stats_p12_7 : statsPow2 12 28672 = (388, 192, 22892) := by decide +kernel

private lemma stats_p13_0 : statsPow2 13 0 = (1028, 509, 46012) := by
  rw [statsPow2, show (0 : ℕ) + 2 ^ 12 = 4096 by decide, stats_p12_0, stats_p12_1]; rfl

private lemma stats_p14_0 : statsPow2 14 0 = (1900, 941, 92833) := by
  have h13_1 : statsPow2 13 8192 = (872, 432, 46821) := by
    rw [statsPow2, show (8192 : ℕ) + 2 ^ 12 = 12288 by decide, stats_p12_2, stats_p12_3]; rfl
  rw [statsPow2, show (0 : ℕ) + 2 ^ 13 = 8192 by decide, stats_p13_0, h13_1]; rfl

private lemma stats_p15_0 : statsPow2 15 0 = (3512, 1746, 185835) := by
  have h13_2 : statsPow2 13 16384 = (825, 414, 46854) := by
    rw [statsPow2, show (16384 : ℕ) + 2 ^ 12 = 20480 by decide, stats_p12_4, stats_p12_5]; rfl
  have h13_3 : statsPow2 13 24576 = (787, 391, 46148) := by
    rw [statsPow2, show (24576 : ℕ) + 2 ^ 12 = 28672 by decide, stats_p12_6, stats_p12_7]; rfl
  have h14_1 : statsPow2 14 16384 = (1612, 805, 93002) := by
    rw [statsPow2, show (16384 : ℕ) + 2 ^ 13 = 24576 by decide, h13_2, h13_3]; rfl
  rw [statsPow2, show (0 : ℕ) + 2 ^ 14 = 16384 by decide, stats_p14_0, h14_1]; rfl

private lemma not_prime_even_gt2 {M : ℕ} (h2 : 2 ∣ M) (hgt : 2 < M) : ¬ M.Prime := by
  intro h; rcases h.eq_one_or_self_of_dvd 2 h2 with h1 | h2' <;> omega

private lemma primesLE_le_of_sum {M B : ℕ} (hM : ¬ M.Prime)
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

private lemma primesLE_mod4_le_of_sum {M B : ℕ} (hM : ¬ M.Prime)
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

private lemma primesLE_3162_le : (Nat.primesLE 3162).card ≤ 446 := by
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

private lemma primesLE_4096_le : (Nat.primesLE 4096).card ≤ 564 := by
  apply primesLE_le_of_sum (not_prime_even_gt2 ⟨2048, by norm_num⟩ (by norm_num))
  have h := (statsPow2_eq_sums 12 0).1; rw [stats_p12_0] at h
  have h0 : (0 : ℕ) + 2 ^ 12 = 4096 := by norm_num
  rw [h0] at h; exact h.symm

private lemma primesLE_8192_le : (Nat.primesLE 8192).card ≤ 1028 := by
  apply primesLE_le_of_sum (not_prime_even_gt2 ⟨4096, by norm_num⟩ (by norm_num))
  have h := (statsPow2_eq_sums 13 0).1; rw [stats_p13_0] at h
  have h0 : (0 : ℕ) + 2 ^ 13 = 8192 := by norm_num
  rw [h0] at h; exact h.symm

private lemma primesLE_16384_le : (Nat.primesLE 16384).card ≤ 1900 := by
  apply primesLE_le_of_sum (not_prime_even_gt2 ⟨8192, by norm_num⟩ (by norm_num))
  have h := (statsPow2_eq_sums 14 0).1; rw [stats_p14_0] at h
  have h0 : (0 : ℕ) + 2 ^ 14 = 16384 := by norm_num
  rw [h0] at h; exact h.symm

private lemma primesLE_32768_le : (Nat.primesLE 32768).card ≤ 3512 := by
  apply primesLE_le_of_sum (not_prime_even_gt2 ⟨16384, by norm_num⟩ (by norm_num))
  have h := (statsPow2_eq_sums 15 0).1; rw [stats_p15_0] at h
  have h0 : (0 : ℕ) + 2 ^ 15 = 32768 := by norm_num
  rw [h0] at h; exact h.symm

private lemma primesLE_4096_mod4_le : ((Nat.primesLE 4096).filter (fun p => p % 4 = 1)).card ≤ 276 := by
  apply primesLE_mod4_le_of_sum (not_prime_even_gt2 ⟨2048, by norm_num⟩ (by norm_num))
  have h := (statsPow2_eq_sums 12 0).2.1; rw [stats_p12_0] at h
  have h0 : (0 : ℕ) + 2 ^ 12 = 4096 := by norm_num
  rw [h0] at h; exact h.symm

private lemma primesLE_8192_mod4_le : ((Nat.primesLE 8192).filter (fun p => p % 4 = 1)).card ≤ 509 := by
  apply primesLE_mod4_le_of_sum (not_prime_even_gt2 ⟨4096, by norm_num⟩ (by norm_num))
  have h := (statsPow2_eq_sums 13 0).2.1; rw [stats_p13_0] at h
  have h0 : (0 : ℕ) + 2 ^ 13 = 8192 := by norm_num
  rw [h0] at h; exact h.symm

private lemma primesLE_16384_mod4_le : ((Nat.primesLE 16384).filter (fun p => p % 4 = 1)).card ≤ 941 := by
  apply primesLE_mod4_le_of_sum (not_prime_even_gt2 ⟨8192, by norm_num⟩ (by norm_num))
  have h := (statsPow2_eq_sums 14 0).2.1; rw [stats_p14_0] at h
  have h0 : (0 : ℕ) + 2 ^ 14 = 16384 := by norm_num
  rw [h0] at h; exact h.symm

private lemma primesLE_32768_mod4_le : ((Nat.primesLE 32768).filter (fun p => p % 4 = 1)).card ≤ 1746 := by
  apply primesLE_mod4_le_of_sum (not_prime_even_gt2 ⟨16384, by norm_num⟩ (by norm_num))
  have h := (statsPow2_eq_sums 15 0).2.1; rw [stats_p15_0] at h
  have h0 : (0 : ℕ) + 2 ^ 15 = 32768 := by norm_num
  rw [h0] at h; exact h.symm

private lemma theta_32768_ge : (185835 : ℝ) * Real.log 2 ≤ 4 * Erdos848PrimeSum.θ 32768 := by
  have hsum : ∑ x ∈ Finset.Ico 0 32768, (statsStep x).2.2 = 185835 := by
    have h := (statsPow2_eq_sums 15 0).2.2
    rw [stats_p15_0] at h
    have h0 : (0 : ℕ) + 2 ^ 15 = 32768 := by norm_num
    rw [h0] at h; exact h.symm
  rw [Erdos848PrimeSum.theta_eq_sum_primesLE_log]
  have hsub : ((Finset.Ico 0 32768).filter (fun x => isPrimeCand32k x = true ∧ x ≤ 32760)) ⊆
      Nat.primesLE 32768 := by
    intro x hx
    have ⟨_, hc, hle⟩ := Finset.mem_filter.mp hx
    exact Nat.mem_primesLE.mpr ⟨by omega, isPrimeCand32k_imp_prime hle hc⟩
  have h1 : (185835 : ℕ) =
      ∑ x ∈ (Finset.Ico 0 32768).filter (fun x => isPrimeCand32k x = true ∧ x ≤ 32760),
        log2Quarter x := by
    rw [← hsum, ← Finset.sum_filter_add_sum_filter_not (Finset.Ico 0 32768)
      (fun x => isPrimeCand32k x = true ∧ x ≤ 32760)]
    have hzero : ∑ x ∈ (Finset.Ico 0 32768).filter
        (fun x => ¬ (isPrimeCand32k x = true ∧ x ≤ 32760)), (statsStep x).2.2 = 0 := by
      apply Finset.sum_eq_zero; intro x hx
      have hnot := (Finset.mem_filter.mp hx).2
      unfold statsStep
      by_cases hc : isPrimeCand32k x = true
      · have hgt : ¬ x ≤ 32760 := fun hle => hnot ⟨hc, hle⟩
        simp [hc, hgt]
      · simp [hc]
    rw [hzero, add_zero]
    apply Finset.sum_congr rfl; intro x hx
    have ⟨hc, hle⟩ := (Finset.mem_filter.mp hx).2
    simp [statsStep, hc, hle]
  calc (185835 : ℝ) * Real.log 2
      = ((∑ x ∈ (Finset.Ico 0 32768).filter (fun x => isPrimeCand32k x = true ∧ x ≤ 32760),
          log2Quarter x : ℕ) : ℝ) * Real.log 2 := by rw [← h1]; norm_num
    _ = ∑ x ∈ (Finset.Ico 0 32768).filter (fun x => isPrimeCand32k x = true ∧ x ≤ 32760),
          (log2Quarter x : ℝ) * Real.log 2 := by rw [Nat.cast_sum, Finset.sum_mul]
    _ ≤ ∑ x ∈ (Finset.Ico 0 32768).filter (fun x => isPrimeCand32k x = true ∧ x ≤ 32760),
          4 * Real.log (x : ℝ) := by
        apply Finset.sum_le_sum; intro x hx
        have hxpr := (Nat.mem_primesLE.mp (hsub hx)).2
        have hpow : (2 : ℕ) ^ log2Quarter x ≤ x ^ 4 := two_pow_log2Quarter_le hxpr.two_le
        have hpowR : (2 : ℝ) ^ log2Quarter x ≤ (x : ℝ) ^ 4 := by exact_mod_cast hpow
        have hlog := Real.log_le_log (by positivity) hpowR
        simpa [Real.log_pow] using hlog
    _ = 4 * ∑ x ∈ (Finset.Ico 0 32768).filter (fun x => isPrimeCand32k x = true ∧ x ≤ 32760),
          Real.log (x : ℝ) := (Finset.mul_sum ..).symm
    _ ≤ 4 * ∑ x ∈ Nat.primesLE 32768, Real.log (x : ℝ) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        apply Finset.sum_le_sum_of_subset_of_nonneg hsub
        intro x hx _; exact Real.log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp hx).2.one_lt.le)

private lemma prime_count_32k_gt {X : ℕ} (hX : 32768 ≤ X) :
    60 * ((Nat.primesLE X).filter (fun p => 32768 < p)).card + 185835 ≤ 8 * X := by
  let L := (Nat.primesLE X).filter (fun p => 32768 < p)
  have hdisj : Disjoint (Nat.primesLE 32768) L := Finset.disjoint_left.mpr fun p hp1 hp2 => by
    have h1 := (Nat.mem_primesLE.mp hp1).1; have h2 := (Finset.mem_filter.mp hp2).2; omega
  have hunion : Nat.primesLE 32768 ∪ L ⊆ Nat.primesLE X := fun p hp => by
    rcases Finset.mem_union.mp hp with h1 | h2
    · exact Nat.mem_primesLE.mpr ⟨(Nat.mem_primesLE.mp h1).1.trans hX, (Nat.mem_primesLE.mp h1).2⟩
    · exact (Finset.mem_filter.mp h2).1
  have hLtheta : (L.card : ℝ) * (15 * Real.log 2) + Erdos848PrimeSum.θ 32768 ≤
      Erdos848PrimeSum.θ X := by
    rw [Erdos848PrimeSum.theta_eq_sum_primesLE_log, Erdos848PrimeSum.theta_eq_sum_primesLE_log]
    have hLlog : (L.card : ℝ) * (15 * Real.log 2) ≤ ∑ p ∈ L, Real.log (p : ℝ) := by
      calc (L.card : ℝ) * (15 * Real.log 2) = ∑ _p ∈ L, (15 * Real.log 2) := by simp
        _ ≤ ∑ p ∈ L, Real.log (p : ℝ) := by
            apply Finset.sum_le_sum; intro p hp
            have hgt := (Finset.mem_filter.mp hp).2
            have hpow : ((2 : ℝ) ^ (15 : ℕ)) ≤ (p : ℝ) := by
              have : (2 : ℕ) ^ 15 = 32768 := by decide
              exact_mod_cast (show 2 ^ 15 ≤ p by omega)
            simpa [Real.log_pow] using Real.log_le_log (by positivity) hpow
    have hsum_union : (∑ p ∈ Nat.primesLE 32768, Real.log (p : ℝ)) + (∑ p ∈ L, Real.log (p : ℝ)) ≤
        ∑ p ∈ Nat.primesLE X, Real.log (p : ℝ) := by
      rw [← Finset.sum_union hdisj]
      apply Finset.sum_le_sum_of_subset_of_nonneg hunion
      intro p hp _; exact Real.log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt.le)
    linarith
  have hupper := Erdos848PrimeSum.theta_le_log4_mul X
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  rw [hlog4] at hupper
  have hth := theta_32768_ge
  have hLbound : (60 : ℝ) * (L.card : ℝ) + 185835 ≤ 8 * (X : ℝ) := by
    apply (mul_le_mul_iff_right₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mp
    linarith
  exact_mod_cast hLbound

private lemma prime_count_32k {X : ℕ} (hX : 32768 ≤ X) :
    60 * (Nat.primesLE X).card ≤ 8 * X + 60 * 428 := by
  let L := (Nat.primesLE X).filter (fun p => 32768 < p)
  let S := (Nat.primesLE X).filter (fun p => ¬ 32768 < p)
  have hpart : L.card + S.card = (Nat.primesLE X).card := Finset.card_filter_add_card_filter_not _
  have hSsub : S ⊆ Nat.primesLE 32768 := fun p hp => by
    have ⟨hm, hle⟩ := Finset.mem_filter.mp hp
    exact Nat.mem_primesLE.mpr ⟨by omega, (Nat.mem_primesLE.mp hm).2⟩
  have hScard : S.card ≤ 3512 := (Finset.card_le_card hSsub).trans primesLE_32768_le
  have hL : 60 * L.card + 185835 ≤ 8 * X := prime_count_32k_gt hX
  omega

private lemma prime_count_32k_mod4 {X : ℕ} (hX : 32768 ≤ X) :
    60 * ((Nat.primesLE X).filter (fun p => p % 4 = 1)).card + 60 * 1338 ≤ 8 * X := by
  have hsub : (Nat.primesLE X).filter (fun p => p % 4 = 1) ⊆
      ((Nat.primesLE 32768).filter (fun p => p % 4 = 1)) ∪
      ((Nat.primesLE X).filter (fun p => 32768 < p)) := fun p hp => by
    have ⟨hm, hm4⟩ := Finset.mem_filter.mp hp
    by_cases hgt : 32768 < p
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hm, hgt⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨Nat.mem_primesLE.mpr ⟨by omega, (Nat.mem_primesLE.mp hm).2⟩, hm4⟩)
  have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hS := primesLE_32768_mod4_le
  have hL := prime_count_32k_gt hX
  omega

private lemma exists_prime_sq_dvd {n : ℕ} (h : ¬ Squarefree n) : ∃ p, p.Prime ∧ p * p ∣ n := by
  rw [Nat.squarefree_iff_prime_squarefree] at h
  push Not at h
  exact h

private lemma not_sq_dvd_of_dvd {p a b : ℕ} (hp : p.Prime) (hpb : p ∣ b) : ¬ p * p ∣ a * b + 1 := by
  intro h
  have h1 : p ∣ a * b + 1 := dvd_trans (dvd_mul_left p p) h
  have h2 : p ∣ a * b := dvd_mul_of_dvd_right hpb a
  have h3 : p ∣ 1 := (Nat.dvd_add_right h2).mp h1
  exact hp.one_lt.ne' (Nat.dvd_one.mp h3)

private lemma prime_sq_dvd_mul_add_one_iff {p b : ℕ} (hp : p.Prime) (hpb : ¬ p ∣ b) :
    ∃ c < p * p, ∀ a, p * p ∣ a * b + 1 ↔ a % (p * p) = c := by
  have hpp : 0 < p * p := Nat.mul_pos hp.pos hp.pos
  have hcop : Nat.Coprime b (p * p) :=
    Nat.Coprime.mul_right (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpb))
      (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpb))
  set u := ((ZMod.unitOfCoprime b hcop)⁻¹ : (ZMod (p * p))ˣ)
  set c := ((-(u : ZMod (p * p))).val) with hc
  have : NeZero (p * p) := ⟨hpp.ne'⟩
  refine ⟨c, ZMod.val_lt _, fun a => ?_⟩
  have hb : ((b : ZMod (p * p)) * (u : ZMod (p * p))) = 1 := by
    have := Units.mul_inv (ZMod.unitOfCoprime b hcop)
    simp [u, ZMod.coe_unitOfCoprime] at this ⊢
  rw [← ZMod.natCast_eq_zero_iff]
  constructor
  · intro h
    have h' : ((a : ZMod (p * p)) * b + 1) = 0 := by exact_mod_cast h
    have : (a : ZMod (p * p)) = -(u : ZMod (p * p)) := by
      have := congrArg (· * (u : ZMod (p * p))) h'
      simp only [add_mul, zero_mul, one_mul, mul_assoc, hb, mul_one] at this
      exact eq_neg_of_add_eq_zero_left this
    rw [hc, ← this, ZMod.val_natCast]
  · intro h
    have : (a : ZMod (p * p)) = -(u : ZMod (p * p)) := by
      rw [← ZMod.natCast_mod a (p * p), h, hc, ZMod.natCast_zmod_val]
    push_cast
    rw [this, neg_mul, mul_comm (u : ZMod (p * p)) (b : ZMod (p * p)), hb, neg_add_cancel]

private lemma card_Icc_mod_le (N m r : ℕ) (hm : 0 < m) :
    ((Finset.Icc 1 N).filter (fun a => a % m = r)).card ≤ N / m + 1 := by
  have hinj : Set.InjOn (fun a => a / m)
      (((Finset.Icc 1 N).filter (fun a => a % m = r)) : Set ℕ) := by
    intro x hx y hy hdiv
    dsimp only at hdiv
    have hx' := (Finset.mem_filter.mp hx).2
    have hy' := (Finset.mem_filter.mp hy).2
    have h1 := Nat.div_add_mod x m
    have h2 := Nat.div_add_mod y m
    rw [hdiv, hx'] at h1
    rw [hy'] at h2
    linarith
  have hmaps : Set.MapsTo (fun a => a / m)
      (((Finset.Icc 1 N).filter (fun a => a % m = r)) : Set ℕ)
      ((Finset.range (N / m + 1)) : Set ℕ) := by
    intro x hx
    have hle := (Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1).2
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hle))
  simpa using Finset.card_le_card_of_injOn (fun a => a / m) hmaps hinj

private lemma card_Icc_mod_le_one {N m r : ℕ} (hNm : N < m) :
    ((Finset.Icc 1 N).filter (fun a => a % m = r)).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro x hx y hy
  have hx1 := Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1
  have hy1 := Finset.mem_Icc.mp (Finset.mem_filter.mp hy).1
  have hxm := (Finset.mem_filter.mp hx).2
  have hym := (Finset.mem_filter.mp hy).2
  have hdx : x % m = x := Nat.mod_eq_of_lt (by omega)
  have hdy : y % m = y := Nat.mod_eq_of_lt (by omega)
  omega

private lemma card_Icc_mod_coprime_le {N m₁ m₂ r₁ r₂ : ℕ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hcop : Nat.Coprime m₁ m₂) :
    ((Finset.Icc 1 N).filter (fun a => a % m₁ = r₁ ∧ a % m₂ = r₂)).card ≤ N / (m₁ * m₂) + 1 := by
  let S := (Finset.Icc 1 N).filter (fun a => a % m₁ = r₁ ∧ a % m₂ = r₂)
  change S.card ≤ N / (m₁ * m₂) + 1
  by_cases hne : S.Nonempty
  · obtain ⟨a₀, ha₀⟩ := hne
    have hsub : S ⊆ (Finset.Icc 1 N).filter (fun a => a % (m₁ * m₂) = a₀ % (m₁ * m₂)) := by
      intro a ha
      have haI := (Finset.mem_filter.mp ha).1
      have ⟨ha1, ha2⟩ := (Finset.mem_filter.mp ha).2
      have ⟨h01, h02⟩ := (Finset.mem_filter.mp ha₀).2
      have hm1 : a ≡ a₀ [MOD m₁] := by change a % m₁ = a₀ % m₁; omega
      have hm2 : a ≡ a₀ [MOD m₂] := by change a % m₂ = a₀ % m₂; omega
      exact Finset.mem_filter.mpr ⟨haI, (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hm1, hm2⟩⟩
    exact (Finset.card_le_card hsub).trans (card_Icc_mod_le N (m₁ * m₂) (a₀ % (m₁ * m₂)) (Nat.mul_pos hm₁ hm₂))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp

private lemma c7_lower (N : ℕ) : (N - 7) / 25 ≤ ((Finset.Icc 1 N).filter (fun a => a % 25 = 7)).card := by
  let k := (N - 7) / 25
  have hinj : Set.InjOn (fun j => 25 * j + 7) ((Finset.range k) : Set ℕ) := by
    intro x _ y _ h; dsimp only at h; omega
  have hmaps : Set.MapsTo (fun j => 25 * j + 7) ((Finset.range k) : Set ℕ)
      (((Finset.Icc 1 N).filter (fun a => a % 25 = 7)) : Set ℕ) := by
    intro j hj
    have hjk : j < k := Finset.mem_range.mp hj
    have hle : 25 * j + 7 ≤ N := by
      have : 25 * k ≤ N - 7 := Nat.mul_div_le (N - 7) 25
      omega
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by dsimp only; omega, by dsimp only; omega⟩, by dsimp only; omega⟩
  simpa using Finset.card_le_card_of_injOn (fun j => 25 * j + 7) hmaps hinj

private lemma card_mod_union_le {N M B : ℕ} (hM : 0 < M) (P : ℕ → Prop) [DecidablePred P]
    (hmod : ∀ a, P (a % M) ↔ P a)
    (hgood : ((Finset.range M).filter P).card ≤ B) :
    ((Finset.Icc 1 N).filter P).card ≤ B * (N / M + 1) := by
  let goodR := (Finset.range M).filter P
  have hsub : (Finset.Icc 1 N).filter P ⊆
      goodR.biUnion (fun x => (Finset.Icc 1 N).filter (fun a => a % M = x)) := by
    intro a ha
    have ⟨haI, haP⟩ := Finset.mem_filter.mp ha
    have haM : a % M ∈ goodR :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt a hM), (hmod a).mpr haP⟩
    exact Finset.mem_biUnion.mpr ⟨a % M, haM, Finset.mem_filter.mpr ⟨haI, rfl⟩⟩
  calc ((Finset.Icc 1 N).filter P).card
      ≤ (goodR.biUnion (fun x => (Finset.Icc 1 N).filter (fun a => a % M = x))).card := Finset.card_le_card hsub
    _ ≤ ∑ x ∈ goodR, ((Finset.Icc 1 N).filter (fun a => a % M = x)).card := Finset.card_biUnion_le
    _ ≤ ∑ _x ∈ goodR, (N / M + 1) := Finset.sum_le_sum fun x _ => card_Icc_mod_le N M x hM
    _ = goodR.card * (N / M + 1) := by simp
    _ ≤ B * (N / M + 1) := Nat.mul_le_mul_right _ hgood

private lemma crt_237_union_le (N r c₂ c₃ c₇ : ℕ) (hr : r < 25) (h2 : c₂ < 4) (h3 : c₃ < 9) (h7 : c₇ < 49) :
    ((Finset.Icc 1 N).filter (fun a => a % 25 = r ∧ (a % 4 = c₂ ∨ a % 9 = c₃ ∨ a % 49 = c₇))).card ≤
      612 * (N / 44100 + 1) := by
  apply card_mod_union_le (by norm_num : 0 < 44100) (fun a => a % 25 = r ∧ (a % 4 = c₂ ∨ a % 9 = c₃ ∨ a % 49 = c₇))
  · intro a
    rw [Nat.mod_mod_of_dvd a (by norm_num : 25 ∣ 44100),
        Nat.mod_mod_of_dvd a (by norm_num : 4 ∣ 44100),
        Nat.mod_mod_of_dvd a (by norm_num : 9 ∣ 44100),
        Nat.mod_mod_of_dvd a (by norm_num : 49 ∣ 44100)]
  · let goodR := (Finset.range 44100).filter (fun x => x % 25 = r ∧ (x % 4 = c₂ ∨ x % 9 = c₃ ∨ x % 49 = c₇))
    change goodR.card ≤ 612
    let allR := (Finset.range 44100).filter (fun x => x % 25 = r)
    let avoidR := (Finset.range 44100).filter (fun x => x % 25 = r ∧ x % 4 ≠ c₂ ∧ x % 9 ≠ c₃ ∧ x % 49 ≠ c₇)
    have hpart : goodR.card + avoidR.card = allR.card := by
      have h1 : goodR = allR.filter (fun x => x % 4 = c₂ ∨ x % 9 = c₃ ∨ x % 49 = c₇) := by
        ext x; simp [goodR, allR, and_assoc]
      have h2' : avoidR = allR.filter (fun x => ¬ (x % 4 = c₂ ∨ x % 9 = c₃ ∨ x % 49 = c₇)) := by
        ext x; simp [avoidR, allR, not_or, and_assoc]
      rw [h1, h2']
      exact Finset.card_filter_add_card_filter_not _
    have hall : allR.card = 1764 := by
      have hbij : allR = (Finset.range 1764).image (fun j => 25 * j + r) := by
        ext x
        simp only [allR, Finset.mem_filter, Finset.mem_range, Finset.mem_image]
        constructor
        · rintro ⟨hx, hxr⟩; exact ⟨x / 25, by omega, by omega⟩
        · rintro ⟨j, hj, rfl⟩; exact ⟨by omega, by omega⟩
      rw [hbij, Finset.card_image_of_injective _ (fun x y h => by omega), Finset.card_range]
    let T := ((Finset.range 4).erase c₂) ×ˢ (((Finset.range 9).erase c₃) ×ˢ ((Finset.range 49).erase c₇))
    have hTcard : T.card = 1152 := by
      simp [T, Finset.card_product, Finset.card_erase_of_mem (Finset.mem_range.mpr h2),
            Finset.card_erase_of_mem (Finset.mem_range.mpr h3),
            Finset.card_erase_of_mem (Finset.mem_range.mpr h7)]
    let crtMap (t : ℕ × ℕ × ℕ) : ℕ :=
      let a1 := (Nat.chineseRemainder (by decide : Nat.Coprime 25 4) r t.1).val
      let a2 := (Nat.chineseRemainder (by decide : Nat.Coprime 9 49) t.2.1 t.2.2).val
      (Nat.chineseRemainder (by decide : Nat.Coprime 100 441) a1 a2).val % 44100
    have hcrt_mod (t : ℕ × ℕ × ℕ) (ht : t ∈ T) :
        crtMap t % 25 = r ∧ crtMap t % 4 = t.1 ∧ crtMap t % 9 = t.2.1 ∧ crtMap t % 49 = t.2.2 := by
      have ht1 : t.1 < 4 := Finset.mem_range.mp (Finset.mem_of_mem_erase (Finset.mem_product.mp ht).1)
      have ht2 : t.2.1 < 9 := Finset.mem_range.mp (Finset.mem_of_mem_erase (Finset.mem_product.mp (Finset.mem_product.mp ht).2).1)
      have ht3 : t.2.2 < 49 := Finset.mem_range.mp (Finset.mem_of_mem_erase (Finset.mem_product.mp (Finset.mem_product.mp ht).2).2)
      let x1 := Nat.chineseRemainder (by decide : Nat.Coprime 25 4) r t.1
      let x2 := Nat.chineseRemainder (by decide : Nat.Coprime 9 49) t.2.1 t.2.2
      let x3 := Nat.chineseRemainder (by decide : Nat.Coprime 100 441) x1.val x2.val
      have hx3_100 : x3.val ≡ x1.val [MOD 100] := x3.property.1
      have hx3_441 : x3.val ≡ x2.val [MOD 441] := x3.property.2
      have hmodM : crtMap t ≡ x3.val [MOD 44100] := Nat.mod_modEq x3.val 44100
      have hm25 : crtMap t ≡ r [MOD 25] :=
        ((hmodM.of_dvd (by norm_num : 25 ∣ 44100)).trans (hx3_100.of_dvd (by norm_num : 25 ∣ 100))).trans x1.property.1
      have hm4 : crtMap t ≡ t.1 [MOD 4] :=
        ((hmodM.of_dvd (by norm_num : 4 ∣ 44100)).trans (hx3_100.of_dvd (by norm_num : 4 ∣ 100))).trans x1.property.2
      have hm9 : crtMap t ≡ t.2.1 [MOD 9] :=
        ((hmodM.of_dvd (by norm_num : 9 ∣ 44100)).trans (hx3_441.of_dvd (by norm_num : 9 ∣ 441))).trans x2.property.1
      have hm49 : crtMap t ≡ t.2.2 [MOD 49] :=
        ((hmodM.of_dvd (by norm_num : 49 ∣ 44100)).trans (hx3_441.of_dvd (by norm_num : 49 ∣ 441))).trans x2.property.2
      rw [Nat.ModEq] at hm25 hm4 hm9 hm49
      exact ⟨hm25.trans (Nat.mod_eq_of_lt hr), hm4.trans (Nat.mod_eq_of_lt ht1),
             hm9.trans (Nat.mod_eq_of_lt ht2), hm49.trans (Nat.mod_eq_of_lt ht3)⟩
    have hmaps : Set.MapsTo crtMap (T : Set (ℕ × ℕ × ℕ)) (avoidR : Set ℕ) := by
      intro t ht
      have ⟨hm25, hm4, hm9, hm49⟩ := hcrt_mod t ht
      have hne1 : t.1 ≠ c₂ := (Finset.mem_erase.mp (Finset.mem_product.mp ht).1).1
      have hne2 : t.2.1 ≠ c₃ := (Finset.mem_erase.mp (Finset.mem_product.mp (Finset.mem_product.mp ht).2).1).1
      have hne3 : t.2.2 ≠ c₇ := (Finset.mem_erase.mp (Finset.mem_product.mp (Finset.mem_product.mp ht).2).2).1
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by norm_num)),
        hm25, hm4 ▸ hne1, hm9 ▸ hne2, hm49 ▸ hne3⟩
    have hinj : Set.InjOn crtMap (T : Set (ℕ × ℕ × ℕ)) := by
      intro s hs t ht heq
      have hs' := hcrt_mod s hs
      have ht' := hcrt_mod t ht
      rw [heq] at hs'
      ext <;> omega
    have havoid : 1152 ≤ avoidR.card := hTcard ▸ Finset.card_le_card_of_injOn crtMap hmaps hinj
    omega

private lemma crt_23_union_le (N r c₂ c₃ : ℕ) (hr : r < 25) (h2 : c₂ < 4) (h3 : c₃ < 9) :
    ((Finset.Icc 1 N).filter (fun a => a % 25 = r ∧ (a % 4 = c₂ ∨ a % 9 = c₃))).card ≤
      12 * (N / 900 + 1) := by
  apply card_mod_union_le (by norm_num : 0 < 900) (fun a => a % 25 = r ∧ (a % 4 = c₂ ∨ a % 9 = c₃))
  · intro a
    rw [Nat.mod_mod_of_dvd a (by norm_num : 25 ∣ 900),
        Nat.mod_mod_of_dvd a (by norm_num : 4 ∣ 900),
        Nat.mod_mod_of_dvd a (by norm_num : 9 ∣ 900)]
  · let goodR := (Finset.range 900).filter (fun x => x % 25 = r ∧ (x % 4 = c₂ ∨ x % 9 = c₃))
    change goodR.card ≤ 12
    let allR := (Finset.range 900).filter (fun x => x % 25 = r)
    let avoidR := (Finset.range 900).filter (fun x => x % 25 = r ∧ x % 4 ≠ c₂ ∧ x % 9 ≠ c₃)
    have hpart : goodR.card + avoidR.card = allR.card := by
      have h1 : goodR = allR.filter (fun x => x % 4 = c₂ ∨ x % 9 = c₃) := by ext x; simp [goodR, allR, and_assoc]
      have h2' : avoidR = allR.filter (fun x => ¬ (x % 4 = c₂ ∨ x % 9 = c₃)) := by ext x; simp [avoidR, allR, not_or, and_assoc]
      rw [h1, h2']; exact Finset.card_filter_add_card_filter_not _
    have hall : allR.card = 36 := by
      have hbij : allR = (Finset.range 36).image (fun j => 25 * j + r) := by
        ext x
        simp only [allR, Finset.mem_filter, Finset.mem_range, Finset.mem_image]
        constructor
        · rintro ⟨hx, hxr⟩; exact ⟨x / 25, by omega, by omega⟩
        · rintro ⟨j, hj, rfl⟩; exact ⟨by omega, by omega⟩
      rw [hbij, Finset.card_image_of_injective _ (fun x y h => by omega), Finset.card_range]
    let T := ((Finset.range 4).erase c₂) ×ˢ ((Finset.range 9).erase c₃)
    have hTcard : T.card = 24 := by
      simp [T, Finset.card_product, Finset.card_erase_of_mem (Finset.mem_range.mpr h2),
            Finset.card_erase_of_mem (Finset.mem_range.mpr h3)]
    let crtMap (t : ℕ × ℕ) : ℕ :=
      let a1 := (Nat.chineseRemainder (by decide : Nat.Coprime 25 4) r t.1).val
      (Nat.chineseRemainder (by decide : Nat.Coprime 100 9) a1 t.2).val % 900
    have hcrt_mod (t : ℕ × ℕ) (ht : t ∈ T) :
        crtMap t % 25 = r ∧ crtMap t % 4 = t.1 ∧ crtMap t % 9 = t.2 := by
      have ht1 : t.1 < 4 := Finset.mem_range.mp (Finset.mem_of_mem_erase (Finset.mem_product.mp ht).1)
      have ht2 : t.2 < 9 := Finset.mem_range.mp (Finset.mem_of_mem_erase (Finset.mem_product.mp ht).2)
      let x1 := Nat.chineseRemainder (by decide : Nat.Coprime 25 4) r t.1
      let x2 := Nat.chineseRemainder (by decide : Nat.Coprime 100 9) x1.val t.2
      have hmodM : crtMap t ≡ x2.val [MOD 900] := Nat.mod_modEq x2.val 900
      have hm25 : crtMap t ≡ r [MOD 25] :=
        ((hmodM.of_dvd (by norm_num : 25 ∣ 900)).trans (x2.property.1.of_dvd (by norm_num : 25 ∣ 100))).trans x1.property.1
      have hm4 : crtMap t ≡ t.1 [MOD 4] :=
        ((hmodM.of_dvd (by norm_num : 4 ∣ 900)).trans (x2.property.1.of_dvd (by norm_num : 4 ∣ 100))).trans x1.property.2
      have hm9 : crtMap t ≡ t.2 [MOD 9] := (hmodM.of_dvd (by norm_num : 9 ∣ 900)).trans x2.property.2
      rw [Nat.ModEq] at hm25 hm4 hm9
      exact ⟨hm25.trans (Nat.mod_eq_of_lt hr), hm4.trans (Nat.mod_eq_of_lt ht1), hm9.trans (Nat.mod_eq_of_lt ht2)⟩
    have hmaps : Set.MapsTo crtMap (T : Set (ℕ × ℕ)) (avoidR : Set ℕ) := by
      intro t ht
      have ⟨hm25, hm4, hm9⟩ := hcrt_mod t ht
      have hne1 : t.1 ≠ c₂ := (Finset.mem_erase.mp (Finset.mem_product.mp ht).1).1
      have hne2 : t.2 ≠ c₃ := (Finset.mem_erase.mp (Finset.mem_product.mp ht).2).1
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (by norm_num)),
        hm25, hm4 ▸ hne1, hm9 ▸ hne2⟩
    have hinj : Set.InjOn crtMap (T : Set (ℕ × ℕ)) := by
      intro s hs t ht heq
      have hs' := hcrt_mod s hs
      have ht' := hcrt_mod t ht
      rw [heq] at hs'
      ext <;> omega
    have havoid : 24 ≤ avoidR.card := hTcard ▸ Finset.card_le_card_of_injOn crtMap hmaps hinj
    omega

private lemma sum_inv_sq_odd_ge_401 (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ 401 ≤ p) :
    ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 1 / 796 := by
  let f (m : ℕ) : ℝ := 1 / (4 * ((m : ℝ) - 1)) - 1 / (4 * (m : ℝ))
  have hf_nn : ∀ m : ℕ, 200 ≤ m → 0 ≤ f m := by
    intro m hm
    have hmR : (200 : ℝ) ≤ m := by exact_mod_cast hm
    dsimp [f]
    exact sub_nonneg.mpr (one_div_le_one_div_of_le (by linarith) (by linarith))
  have hM : ∃ M, 200 ≤ M ∧ ∀ p ∈ P, p / 2 < M := by
    refine ⟨max 200 (P.sup id / 2 + 1), le_max_left _ _, fun p hp => ?_⟩
    have : p ≤ P.sup id := Finset.le_sup (f := id) hp
    have : p / 2 ≤ P.sup id / 2 := Nat.div_le_div_right this
    omega
  obtain ⟨M, hM200, hMP⟩ := hM
  have hinj : Set.InjOn (fun p => p / 2) (P : Set ℕ) := by
    intro p hp q hq heq
    dsimp only at heq
    have ⟨hpp, hp401⟩ := hP p hp
    have ⟨hqp, hq401⟩ := hP q hq
    have hp_odd : p % 2 = 1 := Nat.odd_iff.mp (hpp.odd_of_ne_two (by omega))
    have hq_odd : q % 2 = 1 := Nat.odd_iff.mp (hqp.odd_of_ne_two (by omega))
    omega
  have hmaps : Set.MapsTo (fun p => p / 2) (P : Set ℕ) ((Finset.Ico 200 M) : Set ℕ) := by
    intro p hp
    have ⟨_, hp401⟩ := hP p hp
    exact Finset.mem_Ico.mpr ⟨by dsimp only; omega, hMP p hp⟩
  have hterm : ∀ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2 ≤ f (p / 2) := by
    intro p hp
    have ⟨hpp, hp401⟩ := hP p hp
    have hp_odd : p % 2 = 1 := Nat.odd_iff.mp (hpp.odd_of_ne_two (by omega))
    have hp_eq : (p : ℝ) = 2 * ((p / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast (show p = 2 * (p / 2) + 1 by omega)
    have hm : (200 : ℝ) ≤ (p / 2 : ℕ) := by exact_mod_cast (show 200 ≤ p / 2 by omega)
    dsimp [f]
    rw [hp_eq]
    have h1 : (0 : ℝ) < (2 * ((p / 2 : ℕ) : ℝ) + 1) ^ 2 := by positivity
    have h2 : (0 : ℝ) < 4 * (((p / 2 : ℕ) : ℝ) - 1) := by linarith
    have h3 : (0 : ℝ) < 4 * ((p / 2 : ℕ) : ℝ) := by linarith
    rw [div_sub_div _ _ h2.ne' h3.ne', div_le_div_iff₀ h1 (mul_pos h2 h3)]
    nlinarith
  have htele : ∑ m ∈ Finset.Ico 200 M, f m = 1 / 796 - 1 / (4 * ((M : ℝ) - 1)) := by
    clear hMP hmaps
    induction M, hM200 using Nat.le_induction with
    | base => simp only [Finset.Ico_self, Finset.sum_empty]; norm_num
    | succ k hk ih =>
      rw [Finset.sum_Ico_succ_top hk, ih]
      dsimp [f]; push_cast; ring
  calc ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2
      ≤ ∑ p ∈ P, f (p / 2) := Finset.sum_le_sum hterm
    _ = ∑ m ∈ P.image (fun p => p / 2), f m := (Finset.sum_image (fun x hx y hy h => hinj hx hy h)).symm
    _ ≤ ∑ m ∈ Finset.Ico 200 M, f m := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro m hm; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hm; exact hmaps hp
        · intro m hm _; exact hf_nn m (Finset.mem_Ico.mp hm).1
    _ = 1 / 796 - 1 / (4 * ((M : ℝ) - 1)) := htele
    _ ≤ 1 / 796 := by
        have hM' : (200 : ℝ) ≤ M := by exact_mod_cast hM200
        have hpos : (0 : ℝ) < 4 * ((M : ℝ) - 1) := by linarith
        have : (0 : ℝ) ≤ 1 / (4 * ((M : ℝ) - 1)) := div_nonneg (by norm_num) hpos.le
        linarith

private def primes400 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73,
   79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163,
   167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251,
   257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349,
   353, 359, 367, 373, 379, 383, 389, 397]

private lemma prime_le_400_mem {p : ℕ} (hp : p.Prime) (hle : p ≤ 400) : p ∈ primes400 := by
  have hchk : ∀ n : Fin 401, n.val.Prime → n.val ∈ primes400 := by decide +kernel
  exact hchk ⟨p, by omega⟩ hp

private lemma sum_inv_sq_list_nat_le {L : List ℕ} {B : ℕ} (hnd : L.Nodup) (hpos : ∀ p ∈ L, 0 < p)
    (hsum : (L.map (fun p => 1000000000 / (p * p) + 1)).sum ≤ B)
    {P : Finset ℕ} (hsub : ∀ p ∈ P, p ∈ L) :
    ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2 ≤ (B : ℝ) / 1000000000 := by
  have hsubF : P ⊆ L.toFinset := fun p hp => List.mem_toFinset.mpr (hsub p hp)
  have hterm : ∀ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2 ≤ ((1000000000 / (p * p) + 1 : ℕ) : ℝ) / 1000000000 := by
    intro p hp
    have hp0 : 0 < p := hpos p (hsub p hp)
    have hpp : 0 < p * p := Nat.mul_pos hp0 hp0
    have hnat : 1000000000 ≤ (1000000000 / (p * p) + 1) * (p * p) := by
      have := Nat.lt_div_mul_add hpp (a := 1000000000)
      nlinarith
    have hreal : (1000000000 : ℝ) ≤ ((1000000000 / (p * p) + 1 : ℕ) : ℝ) * (p : ℝ) ^ 2 := by
      have h1 : ((1000000000 : ℕ) : ℝ) ≤ (((1000000000 / (p * p) + 1) * (p * p) : ℕ) : ℝ) := by exact_mod_cast hnat
      rw [Nat.cast_mul, Nat.cast_mul, show (p : ℝ) * (p : ℝ) = (p : ℝ) ^ 2 by ring] at h1
      simpa using h1
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hfin_sum : ∑ p ∈ L.toFinset, (1000000000 / (p * p) + 1) ≤ B := by
    rw [List.sum_toFinset _ hnd]
    exact hsum
  have hP_sum : ∑ p ∈ P, (1000000000 / (p * p) + 1) ≤ B :=
    (Finset.sum_le_sum_of_subset hsubF).trans hfin_sum
  calc ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2
      ≤ ∑ p ∈ P, ((1000000000 / (p * p) + 1 : ℕ) : ℝ) / 1000000000 := Finset.sum_le_sum hterm
    _ = ((∑ p ∈ P, (1000000000 / (p * p) + 1) : ℕ) : ℝ) / 1000000000 := by
        rw [Nat.cast_sum, Finset.sum_div]
    _ ≤ (B : ℝ) / 1000000000 := by
        apply div_le_div_of_nonneg_right _ (by norm_num)
        exact_mod_cast hP_sum


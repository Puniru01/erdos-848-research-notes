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


private lemma theta_32768_ge (hstats : statsPow2 15 0 = (3512, 1746, 185835)) : (185835 : ℝ) * Real.log 2 ≤ 4 * Erdos848PrimeSum.θ 32768 := by
  have hsum : ∑ x ∈ Finset.Ico 0 32768, (statsStep x).2.2 = 185835 := by
    have h := (statsPow2_eq_sums 15 0).2.2
    rw [hstats] at h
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
    apply hsum.symm.trans
    have hzero : ∑ x ∈ (Finset.Ico 0 32768).filter
        (fun x => ¬ (isPrimeCand32k x = true ∧ x ≤ 32760)), (statsStep x).2.2 = 0 := by
      apply Finset.sum_eq_zero; intro x hx
      have hnot := (Finset.mem_filter.mp hx).2
      unfold statsStep
      by_cases hc : isPrimeCand32k x = true
      · have hgt : ¬ x ≤ 32760 := fun hle => hnot ⟨hc, hle⟩
        simp [hc, hgt]
      · simp [hc]
    have hgood : (∑ x ∈ (Finset.Ico 0 32768).filter (fun x => isPrimeCand32k x = true ∧ x ≤ 32760), (statsStep x).2.2) = (∑ x ∈ (Finset.Ico 0 32768).filter (fun x => isPrimeCand32k x = true ∧ x ≤ 32760), log2Quarter x) := by
      apply Finset.sum_congr rfl; intro x hx
      have ⟨hc, hle⟩ := (Finset.mem_filter.mp hx).2
      simp [statsStep, hc, hle]
    calc
      (∑ x ∈ (Finset.Ico 0 32768), (statsStep x).2.2) = (∑ x ∈ (Finset.Ico 0 32768).filter (fun x => isPrimeCand32k x = true ∧ x ≤ 32760), (statsStep x).2.2) + (∑ x ∈ (Finset.Ico 0 32768).filter (fun x => ¬ (isPrimeCand32k x = true ∧ x ≤ 32760)), (statsStep x).2.2) :=
        (Finset.sum_filter_add_sum_filter_not (Finset.Ico 0 32768) (fun x => isPrimeCand32k x = true ∧ x ≤ 32760)
          (fun x => (statsStep x).2.2)).symm
      _ = (∑ x ∈ (Finset.Ico 0 32768).filter (fun x => isPrimeCand32k x = true ∧ x ≤ 32760), (statsStep x).2.2) + 0 := congrArg (fun z : ℕ => (∑ x ∈ (Finset.Ico 0 32768).filter (fun x => isPrimeCand32k x = true ∧ x ≤ 32760), (statsStep x).2.2) + z) hzero
      _ = (∑ x ∈ (Finset.Ico 0 32768).filter (fun x => isPrimeCand32k x = true ∧ x ≤ 32760), (statsStep x).2.2) := Nat.add_zero _
      _ = (∑ x ∈ (Finset.Ico 0 32768).filter (fun x => isPrimeCand32k x = true ∧ x ≤ 32760), log2Quarter x) := hgood
  calc (185835 : ℝ) * Real.log 2
      = ((∑ x ∈ (Finset.Ico 0 32768).filter (fun x => isPrimeCand32k x = true ∧ x ≤ 32760),
          log2Quarter x : ℕ) : ℝ) * Real.log 2 := by
        exact congrArg (fun z : ℕ => (z : ℝ) * Real.log 2) h1
    _ = (∑ x ∈ (Finset.Ico 0 32768).filter (fun x => isPrimeCand32k x = true ∧ x ≤ 32760), (log2Quarter x : ℝ)) * Real.log 2 :=
      congrArg (fun z : ℝ => z * Real.log 2) (Nat.cast_sum ((Finset.Ico 0 32768).filter (fun x => isPrimeCand32k x = true ∧ x ≤ 32760)) log2Quarter)
    _ = ∑ x ∈ (Finset.Ico 0 32768).filter (fun x => isPrimeCand32k x = true ∧ x ≤ 32760), (log2Quarter x : ℝ) * Real.log 2 :=
      Finset.sum_mul ((Finset.Ico 0 32768).filter (fun x => isPrimeCand32k x = true ∧ x ≤ 32760)) (fun x => (log2Quarter x : ℝ)) (Real.log 2)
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


private lemma prime_count_32k_combine_real (x c t₀ tₓ ell : ℝ)
    (hell : 0 < ell) (hL : c * (15 * ell) + t₀ ≤ tₓ)
    (hU : tₓ ≤ 2 * ell * x) (hT : 185835 * ell ≤ 4 * t₀) :
    60 * c + 185835 ≤ 8 * x := by
  apply (mul_le_mul_iff_right₀ hell).mp
  calc
    ell * (60 * c + 185835) = 4 * (c * (15 * ell)) + 185835 * ell := by ring
    _ ≤ 4 * (c * (15 * ell)) + 4 * t₀ := add_le_add_left hT _
    _ = 4 * (c * (15 * ell) + t₀) := by ring
    _ ≤ 4 * tₓ := mul_le_mul_of_nonneg_left hL (by norm_num)
    _ ≤ 4 * (2 * ell * x) := mul_le_mul_of_nonneg_left hU (by norm_num)
    _ = ell * (8 * x) := by ring


private lemma prime_count_32k_combine_nat (a s l x : ℕ)
    (hpart : l + s = a) (hs : s ≤ 3512) (hl : 60 * l + 185835 ≤ 8 * x) :
    60 * a ≤ 8 * x + 60 * 428 := by omega


private lemma prime_count_32k_combine_mod4 (a s l x : ℕ)
    (hcard : a ≤ s + l) (hs : s ≤ 1746) (hl : 60 * l + 185835 ≤ 8 * x) :
    60 * a + 60 * 1338 ≤ 8 * x := by omega


private lemma prime_count_32k_gt (hstats : statsPow2 15 0 = (3512, 1746, 185835)) {X : ℕ} (hX : 32768 ≤ X) :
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
    calc
      (L.card : ℝ) * (15 * Real.log 2) + (∑ p ∈ Nat.primesLE 32768, Real.log (p : ℝ))
          ≤ (∑ p ∈ L, Real.log (p : ℝ)) + (∑ p ∈ Nat.primesLE 32768, Real.log (p : ℝ)) :=
            add_le_add_right hLlog _
      _ = (∑ p ∈ Nat.primesLE 32768, Real.log (p : ℝ)) + (∑ p ∈ L, Real.log (p : ℝ)) :=
            add_comm _ _
      _ ≤ ∑ p ∈ Nat.primesLE X, Real.log (p : ℝ) := hsum_union
  have hupper := Erdos848PrimeSum.theta_le_log4_mul X
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  rw [hlog4] at hupper
  have hth := theta_32768_ge hstats
  have hLbound : (60 : ℝ) * (L.card : ℝ) + 185835 ≤ 8 * (X : ℝ) := by
    exact prime_count_32k_combine_real (X : ℝ) (L.card : ℝ)
      (Erdos848PrimeSum.θ 32768) (Erdos848PrimeSum.θ X) (Real.log 2)
      (Real.log_pos (by norm_num : (1 : ℝ) < 2)) hLtheta hupper hth
  exact_mod_cast hLbound


private lemma prime_count_32k (hstats : statsPow2 15 0 = (3512, 1746, 185835)) (hpi : (Nat.primesLE 32768).card ≤ 3512) {X : ℕ} (hX : 32768 ≤ X) :
    60 * (Nat.primesLE X).card ≤ 8 * X + 60 * 428 := by
  let L := (Nat.primesLE X).filter (fun p => 32768 < p)
  let S := (Nat.primesLE X).filter (fun p => ¬ 32768 < p)
  have hpart : L.card + S.card = (Nat.primesLE X).card := Finset.card_filter_add_card_filter_not _
  have hSsub : S ⊆ Nat.primesLE 32768 := fun p hp => by
    have ⟨hm, hle⟩ := Finset.mem_filter.mp hp
    exact Nat.mem_primesLE.mpr ⟨by omega, (Nat.mem_primesLE.mp hm).2⟩
  have hScard : S.card ≤ 3512 := (Finset.card_le_card hSsub).trans hpi
  have hL : 60 * L.card + 185835 ≤ 8 * X := prime_count_32k_gt hstats hX
  exact prime_count_32k_combine_nat (Nat.primesLE X).card S.card L.card X hpart hScard hL


private lemma prime_count_32k_mod4 (hstats : statsPow2 15 0 = (3512, 1746, 185835)) (hpi4 : ((Nat.primesLE 32768).filter (fun p => p % 4 = 1)).card ≤ 1746) {X : ℕ} (hX : 32768 ≤ X) :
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
  have hS := hpi4
  have hL := prime_count_32k_gt hstats hX
  exact prime_count_32k_combine_mod4
    ((Nat.primesLE X).filter (fun p => p % 4 = 1)).card
    ((Nat.primesLE 32768).filter (fun p => p % 4 = 1)).card
    ((Nat.primesLE X).filter (fun p => 32768 < p)).card X hcard hS hL


end OMA.P_Erdos848_R1_H2_R1_H1
end Middle848

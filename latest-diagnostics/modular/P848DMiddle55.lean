import P848DMiddle54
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
lemma fibre_spacing_mod25 {b N K d x y p q : ℕ} (bp : 0 < b) (hK : K ≤ 48) (hd : 2 ≤ d)
    (hy : y ≤ N) (ex : d * p ^ 2 = b * x + 1) (ey : d * q ^ 2 = b * y + 1)
    (big : N < K * p) (hlt : p < q) (hm : 2 * p ≡ 2 * q [MOD 25 * b]) : False := by
  have hgap : 2 * p + 25 * b ≤ 2 * q := hm.add_le_of_lt (by omega)
  let t := q - p
  have hq_eq : q = p + t := by omega
  have ht : 25 * b ≤ 2 * t := by omega
  have hmul : 25 * b * p ≤ 2 * p * t := by nlinarith
  have hNbp : b * N < 48 * b * p := by
    have h1 : b * N < b * (K * p) := Nat.mul_lt_mul_of_pos_left big bp
    have h2 : K * p ≤ 48 * p := Nat.mul_le_mul_right p hK
    nlinarith
  have hbt : b * N < d * (2 * p * t) := by nlinarith
  have he : b * y = b * x + d * (2 * p * t + t ^ 2) := by
    rw [hq_eq] at ey; nlinarith
  have hby : b * y ≤ b * N := Nat.mul_le_mul_left b hy
  nlinarith

lemma fibre_card_le_general {N K b d step w : ℕ} (hN : 0 < N) (hb : 0 < b) (hd : 0 < d)
    (hstep : 0 < step) (hw : K * b ≤ 2 * d * step * (1 + w))
    (T : Finset ℕ) (p : ℕ → ℕ)
    (hdom : ∀ a ∈ T, a ≤ N)
    (heq : ∀ a ∈ T, d * (p a) ^ 2 = b * a + 1)
    (hbig : ∀ a ∈ T, N < K * p a)
    (hstep_dvd : ∀ x ∈ T, ∀ y ∈ T, p x ≤ p y → step ∣ p y - p x) :
    T.card ≤ 1 + w := by
  by_cases hne : T.Nonempty
  · set pmin := (T.image p).min' (hne.image p)
    obtain ⟨a₀, ha₀T, hp₀⟩ := Finset.mem_image.mp (Finset.min'_mem (T.image p) (hne.image p))
    change p a₀ = pmin at hp₀
    have hmin_le : ∀ a ∈ T, pmin ≤ p a := fun a ha => Finset.min'_le _ _ (Finset.mem_image_of_mem p ha)
    let idx (a : ℕ) : ℕ := (p a - pmin) / step
    have hinj : Set.InjOn idx (T : Set ℕ) := by
      intro x hx y hy hidx
      dsimp only [idx] at hidx
      have h1 : step ∣ p x - pmin := by rw [← hp₀]; exact hstep_dvd a₀ ha₀T x hx (by rw [hp₀]; exact hmin_le x hx)
      have h2 : step ∣ p y - pmin := by rw [← hp₀]; exact hstep_dvd a₀ ha₀T y hy (by rw [hp₀]; exact hmin_le y hy)
      have hpx_sub : p x - pmin = step * ((p x - pmin) / step) := (Nat.mul_div_cancel' h1).symm
      have hpy_sub : p y - pmin = step * ((p y - pmin) / step) := (Nat.mul_div_cancel' h2).symm
      rw [hidx] at hpx_sub
      have hpx_ge := hmin_le x hx
      have hpy_ge := hmin_le y hy
      have hpeq : p x = p y := by omega
      have hx_eq := heq x hx
      have hy_eq := heq y hy
      rw [hpeq] at hx_eq
      have : b * x = b * y := by omega
      exact Nat.eq_of_mul_eq_mul_left hb this
    have hmaps : Set.MapsTo idx (T : Set ℕ) ((Finset.range (1 + w)) : Set ℕ) := by
      intro a ha
      rw [Finset.mem_coe, Finset.mem_range]
      dsimp only [idx]
      have hge : pmin ≤ p a := hmin_le a ha
      have ha_eq := heq a ha
      have h0_eq := heq a₀ ha₀T
      rw [hp₀] at h0_eq
      have hdiff : d * ((p a - pmin) * (p a + pmin)) = b * (a - a₀) := by
        have hba : a₀ ≤ a := by
          have : pmin ^ 2 ≤ (p a) ^ 2 := Nat.pow_le_pow_left hge 2
          nlinarith
        zify [hge, hba]
        have haZ : (d : ℤ) * (p a : ℤ) ^ 2 = (b : ℤ) * (a : ℤ) + 1 := by exact_mod_cast ha_eq
        have h0Z : (d : ℤ) * (pmin : ℤ) ^ 2 = (b : ℤ) * (a₀ : ℤ) + 1 := by exact_mod_cast h0_eq
        linear_combination haZ - h0Z
      have hsum_big : 2 * N < K * (p a + pmin) := by
        have h1 := hbig a ha
        have h2 := hbig a₀ ha₀T
        rw [hp₀] at h2
        rw [mul_add]; omega
      have hba_lt : a - a₀ ≤ N := le_trans (Nat.sub_le a a₀) (hdom a ha)
      by_cases hpa_eq : p a = pmin
      · rw [hpa_eq, Nat.sub_self, Nat.zero_div]; omega
      · have hsub_pos : 0 < p a - pmin := by omega
        have hmul1 : 2 * d * (p a - pmin) * N < K * (d * ((p a - pmin) * (p a + pmin))) := by
          have := Nat.mul_lt_mul_of_pos_left hsum_big (Nat.mul_pos hd hsub_pos)
          linarith
        rw [hdiff] at hmul1
        have hmul2 : K * (b * (a - a₀)) ≤ K * b * N := by
          have := Nat.mul_le_mul_left (K * b) hba_lt
          linarith
        have hlt_N : 2 * d * (p a - pmin) * N < K * b * N := lt_of_lt_of_le hmul1 hmul2
        have hlt : 2 * d * (p a - pmin) < K * b := Nat.lt_of_mul_lt_mul_right hlt_N
        have hlt_step : 2 * d * (p a - pmin) < 2 * d * (step * (1 + w)) := by nlinarith
        have hlt_s : p a - pmin < step * (1 + w) := Nat.lt_of_mul_lt_mul_left hlt_step
        exact (Nat.div_lt_iff_lt_mul hstep).mpr (by rw [mul_comm]; exact hlt_s)
    simpa using Finset.card_le_card_of_injOn idx hmaps hinj
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp

lemma div_sqfree_and_bound {N K b a p : ℕ} (hN : K * K ≤ N) (ha : a ≤ N) (hb : b ≤ N)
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

lemma div_mod4_eq_one_of_four_dvd {b a d p : ℕ} (h4 : 4 ∣ b) (hp : p.Prime) (hp2 : 2 < p)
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

lemma diag_prime_mod4_ge13 {a p : ℕ} (hstar : a % 25 ≠ 7 ∧ a % 25 ≠ 18)
    (hp : p.Prime) (hdvd : p * p ∣ a * a + 1) : p % 4 = 1 ∧ 13 ≤ p := by
  have hp1 : p ∣ a * a + 1 := dvd_trans (dvd_mul_left p p) hdvd
  have hne2 : p ≠ 2 := by
    intro h2; subst h2
    have hmod : (a * a + 1) % 4 = 0 := Nat.mod_eq_zero_of_dvd hdvd
    have : (a % 4) * (a % 4) % 4 = (a * a) % 4 := (Nat.mul_mod a a 4).symm
    have ha4 : a % 4 < 4 := Nat.mod_lt a (by decide)
    interval_cases (a % 4) <;> omega
  have hne5 : p ≠ 5 := by
    intro h5; subst h5
    have h25 : (a * a + 1) % 25 = 0 := Nat.mod_eq_zero_of_dvd hdvd
    have hchk : ∀ x : Fin 25, (x.val * x.val + 1) % 25 = 0 → x.val = 7 ∨ x.val = 18 := by decide
    have hmod : ((a % 25) * (a % 25) + 1) % 25 = 0 := by
      have : (a * a) % 25 = ((a % 25) * (a % 25)) % 25 := Nat.mul_mod a a 25
      omega
    rcases hchk ⟨a % 25, Nat.mod_lt _ (by decide)⟩ hmod with h7 | h18
    · exact hstar.1 h7
    · exact hstar.2 h18
  have hmod4 : p % 4 = 1 := by
    have : Fact p.Prime := ⟨hp⟩
    have hsq : IsSquare (-1 : ZMod p) := by
      refine ⟨(a : ZMod p), ?_⟩
      have h0 : ((a * a + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hp1
      push_cast at h0
      linear_combination -h0
    have hne3 : p % 4 ≠ 3 := (ZMod.exists_sq_eq_neg_one_iff (p := p)).mp hsq
    have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hne2)
    omega
  have hge13 : 13 ≤ p := by
    by_contra hlt
    push Not at hlt
    have : p ≤ 12 := by omega
    interval_cases p <;> first | omega | exact absurd hp (by decide)
  exact ⟨hmod4, hge13⟩

lemma diag_band_of_eq {N a d p : ℕ} (hN : 14400 ≤ N) (ha : a ≤ N) (hd2 : 2 ≤ d)
    (heq : d * (p * p) = a * a + 1) (hbig : N < 120 * p) :
    ∃ k < diagBands120 d, 2 ^ k * N < 120 * p ∧ 120 * p ≤ 2 ^ (k + 1) * N := by
  have hupper : d * (120 * p) ^ 2 ≤ 14400 * (N * N + 1) := by
    have h1 : a * a + 1 ≤ N * N + 1 := by nlinarith
    have h2 : d * (120 * p) ^ 2 = 14400 * (d * (p * p)) := by ring
    rw [h2, heq]; exact Nat.mul_le_mul_left 14400 h1
  have htop : 120 * p ≤ 2 ^ (diagBands120 d) * N := by
    unfold diagBands120
    split_ifs with h1 h2 h3 h4 h5 h6
    · have : (120 * p) ^ 2 < (2 * N + 1) ^ 2 := by nlinarith
      nlinarith
    · have : (120 * p) ^ 2 < (4 * N + 1) ^ 2 := by nlinarith
      nlinarith
    · have : (120 * p) ^ 2 < (8 * N + 1) ^ 2 := by nlinarith
      nlinarith
    · have : (120 * p) ^ 2 < (16 * N + 1) ^ 2 := by nlinarith
      nlinarith
    · have : (120 * p) ^ 2 < (32 * N + 1) ^ 2 := by nlinarith
      nlinarith
    · have : (120 * p) ^ 2 < (64 * N + 1) ^ 2 := by nlinarith
      nlinarith
    · have : (120 * p) ^ 2 < (128 * N + 1) ^ 2 := by nlinarith
      nlinarith
  have hex : ∀ m : ℕ, 120 * p ≤ 2 ^ m * N → ∃ k < m, 2 ^ k * N < 120 * p ∧ 120 * p ≤ 2 ^ (k + 1) * N := by
    intro m
    induction m with
    | zero => intro h0; simp at h0; omega
    | succ m ih =>
      intro hm
      by_cases hlt : 2 ^ m * N < 120 * p
      · exact ⟨m, Nat.lt_succ_self m, hlt, hm⟩
      · obtain ⟨k, hkm, h1, h2⟩ := ih (by omega)
        exact ⟨k, Nat.lt_succ_of_lt hkm, h1, h2⟩
  exact hex (diagBands120 d) htop

lemma primesLE_mod4_gt_32768_wheel60 (X : ℕ) (hX : 32768 ≤ X) :
    ((Nat.primesLE X).filter (fun p => 32768 < p ∧ p % 4 = 1)).card ≤
      8 * ((X - 32768) / 60 + 1) := by
  let S := (Nat.primesLE X).filter (fun p => 32768 < p ∧ p % 4 = 1)
  let goodR : Finset ℕ := ({1, 13, 17, 29, 37, 41, 49, 53} : Finset ℕ)
  have hgood_card : goodR.card = 8 := by decide
  have hsub : S ⊆ goodR.biUnion (fun r => (Finset.Icc 32769 X).filter (fun p => p % 60 = r)) := by
    intro p hp
    have ⟨hm, hgt, h4⟩ := Finset.mem_filter.mp hp
    have ⟨hle, hpr⟩ := Nat.mem_primesLE.mp hm
    have h3 : p % 3 ≠ 0 := fun h => by
      rcases hpr.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h) with h1 | h2 <;> omega
    have h5 : p % 5 ≠ 0 := fun h => by
      rcases hpr.eq_one_or_self_of_dvd 5 (Nat.dvd_of_mod_eq_zero h) with h1 | h2 <;> omega
    have hmem : p % 60 ∈ goodR := by
      have hlt60 : p % 60 < 60 := Nat.mod_lt p (by decide)
      have h4' : (p % 60) % 4 = 1 := by omega
      have h3' : (p % 60) % 3 ≠ 0 := by omega
      have h5' : (p % 60) % 5 ≠ 0 := by omega
      have hchk : ∀ x : Fin 60, x.val % 4 = 1 → x.val % 3 ≠ 0 → x.val % 5 ≠ 0 → x.val ∈ goodR := by decide
      exact hchk ⟨p % 60, hlt60⟩ h4' h3' h5'
    exact Finset.mem_biUnion.mpr ⟨p % 60, hmem, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hle⟩, rfl⟩⟩
  have hcls : ∀ r ∈ goodR, ((Finset.Icc 32769 X).filter (fun p => p % 60 = r)).card ≤ (X - 32768) / 60 + 1 := by
    intro r _
    have hinj : Set.InjOn (fun p => (p - 32769) / 60)
        (((Finset.Icc 32769 X).filter (fun p => p % 60 = r)) : Set ℕ) := by
      intro x hx y hy hdiv
      dsimp only at hdiv
      have hxI := Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1
      have hyI := Finset.mem_Icc.mp (Finset.mem_filter.mp hy).1
      have hxr := (Finset.mem_filter.mp hx).2
      have hyr := (Finset.mem_filter.mp hy).2
      omega
    have hmaps : Set.MapsTo (fun p => (p - 32769) / 60)
        (((Finset.Icc 32769 X).filter (fun p => p % 60 = r)) : Set ℕ)
        ((Finset.range ((X - 32768) / 60 + 1)) : Set ℕ) := by
      intro x hx
      have hxI := Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)))
    simpa using Finset.card_le_card_of_injOn (fun p => (p - 32769) / 60) hmaps hinj
  calc S.card
      ≤ (goodR.biUnion (fun r => (Finset.Icc 32769 X).filter (fun p => p % 60 = r))).card := Finset.card_le_card hsub
    _ ≤ ∑ r ∈ goodR, ((Finset.Icc 32769 X).filter (fun p => p % 60 = r)).card := Finset.card_biUnion_le
    _ ≤ ∑ _r ∈ goodR, ((X - 32768) / 60 + 1) := Finset.sum_le_sum hcls
    _ = 8 * ((X - 32768) / 60 + 1) := by simp [hgood_card]

lemma diag_two_roots_mod_psq {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ∃ r₁ r₂ : ℕ, ∀ a : ℕ, p * p ∣ a * a + 1 → a % (p * p) = r₁ ∨ a % (p * p) = r₂ := by
  by_cases hex : ∃ a₀ : ℕ, p * p ∣ a₀ * a₀ + 1
  · obtain ⟨a₀, ha₀⟩ := hex
    have hpp : 0 < p * p := Nat.mul_pos hp.pos hp.pos
    refine ⟨a₀ % (p * p), (p * p - a₀ % (p * p)) % (p * p), fun a ha => ?_⟩
    have hdivZ : ((p * p : ℕ) : ℤ) ∣ ((a : ℤ) + (a₀ : ℤ)) * ((a : ℤ) - (a₀ : ℤ)) := by
      have h1 : ((p * p : ℕ) : ℤ) ∣ ((a : ℤ) ^ 2 + 1) := by
        simpa [pow_two] using Int.natCast_dvd_natCast.mpr ha
      have h2 : ((p * p : ℕ) : ℤ) ∣ ((a₀ : ℤ) ^ 2 + 1) := by
        simpa [pow_two] using Int.natCast_dvd_natCast.mpr ha₀
      have hsub := dvd_sub h1 h2
      rwa [show ((a : ℤ) ^ 2 + 1) - ((a₀ : ℤ) ^ 2 + 1) = ((a : ℤ) + (a₀ : ℤ)) * ((a : ℤ) - (a₀ : ℤ)) by ring] at hsub
    have hnotboth : ¬ ((p : ℤ) ∣ (a : ℤ) + (a₀ : ℤ) ∧ (p : ℤ) ∣ (a : ℤ) - (a₀ : ℤ)) := by
      rintro ⟨h1, h2⟩
      have h2a0 : (p : ℤ) ∣ 2 * (a₀ : ℤ) := by
        have := dvd_sub h1 h2
        rwa [show ((a : ℤ) + (a₀ : ℤ)) - ((a : ℤ) - (a₀ : ℤ)) = 2 * (a₀ : ℤ) by ring] at this
      have h2a0N : p ∣ 2 * a₀ := Int.natCast_dvd_natCast.mp (by simpa using h2a0)
      have hpa0 : p ∣ a₀ := (hp.dvd_mul.mp h2a0N).resolve_left (fun h => by
        rcases Nat.prime_two.eq_one_or_self_of_dvd p h with h1' | h2'
        · exact hp.ne_one h1'
        · exact hp2 h2')
      have hp1 : p ∣ 1 := (Nat.dvd_add_right (dvd_mul_of_dvd_left hpa0 a₀)).mp (dvd_trans (dvd_mul_left p p) ha₀)
      exact hp.one_lt.ne' (Nat.dvd_one.mp hp1)
    have hor : ((p * p : ℕ) : ℤ) ∣ (a : ℤ) + (a₀ : ℤ) ∨ ((p * p : ℕ) : ℤ) ∣ (a : ℤ) - (a₀ : ℤ) := by
      by_cases hadd : (p : ℤ) ∣ (a : ℤ) + (a₀ : ℤ)
      · left
        have hnsub : ¬ (p : ℤ) ∣ (a : ℤ) - (a₀ : ℤ) := fun hs => hnotboth ⟨hadd, hs⟩
        have hcop : IsCoprime ((p * p : ℕ) : ℤ) ((a : ℤ) - (a₀ : ℤ)) := by
          have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
          have h1 : IsCoprime (p : ℤ) ((a : ℤ) - (a₀ : ℤ)) := (hpZ.coprime_iff_not_dvd).mpr hnsub
          simpa [Nat.cast_mul] using h1.mul_left h1
        exact hcop.dvd_of_dvd_mul_right hdivZ
      · right
        have hcop : IsCoprime ((p * p : ℕ) : ℤ) ((a : ℤ) + (a₀ : ℤ)) := by
          have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
          have h1 : IsCoprime (p : ℤ) ((a : ℤ) + (a₀ : ℤ)) := (hpZ.coprime_iff_not_dvd).mpr hadd
          simpa [Nat.cast_mul] using h1.mul_left h1
        exact hcop.dvd_of_dvd_mul_left hdivZ
    rcases hor with haddZ | hsubZ
    · right
      have haddN : p * p ∣ a + a₀ := Int.natCast_dvd_natCast.mp (by simpa using haddZ)
      have hm : (a + a₀) % (p * p) = 0 := Nat.mod_eq_zero_of_dvd haddN
      have h1 : (a % (p * p) + a₀ % (p * p)) % (p * p) = 0 := by rwa [← Nat.add_mod]
      have ha_lt : a % (p * p) < p * p := Nat.mod_lt a hpp
      have ha0_lt : a₀ % (p * p) < p * p := Nat.mod_lt a₀ hpp
      by_cases h0 : a₀ % (p * p) = 0
      · rw [h0] at h1 ⊢; simp only [add_zero, Nat.sub_zero, Nat.mod_self] at h1 ⊢
        rw [Nat.mod_eq_of_lt ha_lt] at h1; exact h1
      · have hsum : a % (p * p) + a₀ % (p * p) = p * p := by
          have hgt : 0 < a % (p * p) + a₀ % (p * p) := by omega
          have hlt2 : a % (p * p) + a₀ % (p * p) < 2 * (p * p) := by omega
          obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero h1
          have hk1 : k = 1 := by nlinarith
          rw [hk1, mul_one] at hk; exact hk
        have hdiff : a % (p * p) = p * p - a₀ % (p * p) := by omega
        rw [hdiff]
        exact (Nat.mod_eq_of_lt (by omega)).symm
    · left
      have hmod : (a₀ : ℤ) ≡ (a : ℤ) [ZMOD (p * p : ℕ)] := Int.modEq_iff_dvd.mpr hsubZ
      exact (Int.natCast_modEq_iff.mp hmod).symm
  · exact ⟨0, 0, fun a ha => (hex ⟨a, ha⟩).elim⟩


end OMA.P_Erdos848_R1_H2_R1_H1

end Middle848

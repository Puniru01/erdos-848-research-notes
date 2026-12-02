import MiddleQR848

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

lemma large_prime_qr_master
    {N K b N_hi prod0 mult_base key_extra bound : ℕ}
    (qs tailList D0 : List ℕ) (w : ℕ → ℕ)
    (hNlo : K * K ≤ N) (hN_hi : N ≤ N_hi) (hN_ne : b = N_hi → 25 ∣ b) (hb : b ∈ Icc 1 N)
    (hqs_pr : ∀ q ∈ qs, q.Prime) (hqs_nd : qs.Nodup)
    (hprod0_dvd : prod0 ∣ b) (hprod0_pos : 0 < prod0) (hprod0_no25 : ¬ 25 ∣ prod0) (hdisj : ∀ q ∈ qs, ¬ q ∣ prod0)
    (htail_pos : ∀ x ∈ tailList, 0 < x)
    (htail_ch : tailList.IsChain (fun x y => ∀ q : ℕ, q.Prime → x < q → y ≤ q))
    (htail_cover : ∀ q : ℕ, q.Prime → q ∣ b → ¬ q ∣ prod0 → q ∉ qs → ∀ hne : tailList ≠ [], tailList.head hne ≤ q)
    (htail_prod : N_hi < tailList.prod)
    (hD0_nd : D0.Nodup)
    (hmult : (if 4 ∣ b then 2 else 1) * key_extra * 2 ^ prod0.primeFactors.card ≤ mult_base)
    (hcheck : checkQRTree N_hi tailList w mult_base bound qs prod0 0 D0 = true)
    (S : Finset ℕ)
    (hS : ∀ a ∈ S, a ∈ Icc 1 N ∧ (∃ p, p.Prime ∧ N < K * p ∧ p * p ∣ b * a + 1) ∧
      (∀ q, q.Prime → K * q ≤ N → ¬ q * q ∣ b * a + 1))
    (hD_mem : ∀ a ∈ S, ∀ p : ℕ, p.Prime → N < K * p → p * p ∣ b * a + 1 →
      (b * a + 1) / (p * p) ∈ D0)
    (hfibre : ∀ d ∈ D0, ∀ (T : Finset ℕ) (p : ℕ → ℕ),
      (∀ a ∈ T, a ∈ S ∧ d * (p a) ^ 2 = b * a + 1 ∧ N < K * p a) →
      (∀ x ∈ T, ∀ y ∈ T, (b : ℤ) ∣ 2 * ((p y : ℤ) - (p x : ℤ))) →
      T.card ≤ key_extra * w d) :
    S.card ≤ bound := by
  have hb_pos : 0 < b := (Finset.mem_Icc.mp hb).1
  have hb_le : b ≤ N := (Finset.mem_Icc.mp hb).2
  have hb_le_hi : b ≤ N_hi := le_trans hb_le hN_hi
  let pOf (a : ℕ) : ℕ := if h : a ∈ S then Classical.choose (hS a h).2.1 else 0
  let dOf (a : ℕ) : ℕ := (b * a + 1) / (pOf a * pOf a)
  let D' := D0.filter (fun d => qs.all (fun q => !(decide (q ∣ b)) || isQRBool q d))
  have hd_in_D' : ∀ a ∈ S, dOf a ∈ D' := by
    intro a ha
    have hpa : (pOf a).Prime ∧ N < K * pOf a ∧ pOf a * pOf a ∣ b * a + 1 := by
      simp only [pOf, ha, ↓reduceDIte]; exact Classical.choose_spec (hS a ha).2.1
    have hdiv := div_sqfree_and_bound hNlo (Finset.mem_Icc.mp (hS a ha).1).2 hb_le hpa.2.1 hpa.2.2 (hS a ha).2.2
    refine List.mem_filter.mpr ⟨hD_mem a ha (pOf a) hpa.1 hpa.2.1 hpa.2.2, ?_⟩
    rw [List.all_eq_true]
    intro q hq
    by_cases hqb : q ∣ b
    · simp only [hqb, decide_true, Bool.not_true, Bool.false_or]
      exact isQRBool_of_eq (hqs_pr q hq) hqb hdiv.2.2.2
    · simp [hqb]
  have hS_sub : S ⊆ D'.toFinset.biUnion (fun d => S.filter (fun a => dOf a = d)) := fun a ha =>
    Finset.mem_biUnion.mpr ⟨dOf a, List.mem_toFinset.mpr (hd_in_D' a ha), Finset.mem_filter.mpr ⟨ha, rfl⟩⟩
  let Keys := b.divisors.filter (fun g => Nat.gcd g (b / g) ∣ 2)
  have hkeys_le : Keys.card ≤ (if 4 ∣ b then 2 else 1) * 2 ^ b.primeFactors.card := by
    split_ifs with h4
    · exact count_unitary_keys b hb_pos
    · simpa using count_unitary_keys_not_four_dvd hb_pos h4
  have hSd_le : ∀ d ∈ D'.toFinset, (S.filter (fun a => dOf a = d)).card ≤ Keys.card * (key_extra * w d) := by
    intro d hd
    let Sd := S.filter (fun a => dOf a = d)
    by_cases hne : Sd.Nonempty
    · obtain ⟨a₀, ha₀⟩ := hne
      let r := pOf a₀
      have heq_all : ∀ a ∈ Sd, d * (pOf a) ^ 2 = b * a + 1 ∧ N < K * pOf a := fun a ha => by
        have ⟨haS, hda⟩ := Finset.mem_filter.mp ha
        have hpa : (pOf a).Prime ∧ N < K * pOf a ∧ pOf a * pOf a ∣ b * a + 1 := by
          simp only [pOf, haS, ↓reduceDIte]; exact Classical.choose_spec (hS a haS).2.1
        have hdiv := div_sqfree_and_bound hNlo (Finset.mem_Icc.mp (hS a haS).1).2 hb_le hpa.2.1 hpa.2.2 (hS a haS).2.2
        exact ⟨hda ▸ hdiv.2.2.2, hpa.2.1⟩
      have hr_eq : (d : ℤ) * (r : ℤ) ^ 2 = (b : ℤ) * (a₀ : ℤ) + 1 := by exact_mod_cast (heq_all a₀ ha₀).1
      let gOf (a : ℕ) : ℕ := Int.gcd (b : ℤ) ((pOf a : ℤ) - (r : ℤ))
      have hSd_sub : Sd ⊆ Keys.biUnion (fun g => Sd.filter (fun a => gOf a = g)) := fun a ha => by
        have ha_eq : (d : ℤ) * (pOf a : ℤ) ^ 2 = (b : ℤ) * (a : ℤ) + 1 := by exact_mod_cast (heq_all a ha).1
        have hg_dvd : gOf a ∣ b := by
          have : ((gOf a : ℕ) : ℤ) ∣ (b : ℤ) := Int.gcd_dvd_left ..
          exact_mod_cast this
        have hg_mem : gOf a ∈ Keys :=
          Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hg_dvd, hb_pos.ne'⟩, root_key_valid hb_pos hr_eq ha_eq⟩
        exact Finset.mem_biUnion.mpr ⟨gOf a, hg_mem, Finset.mem_filter.mpr ⟨ha, rfl⟩⟩
      have hdD0 : d ∈ D0 := (List.mem_filter.mp (List.mem_toFinset.mp hd)).1
      calc Sd.card
          ≤ (Keys.biUnion (fun g => Sd.filter (fun a => gOf a = g))).card := Finset.card_le_card hSd_sub
        _ ≤ ∑ g ∈ Keys, (Sd.filter (fun a => gOf a = g)).card := Finset.card_biUnion_le
        _ ≤ ∑ _g ∈ Keys, (key_extra * w d) := by
            apply Finset.sum_le_sum; intro g _
            apply hfibre d hdD0 (Sd.filter (fun a => gOf a = g)) pOf
            · intro a ha
              have haSd := (Finset.mem_filter.mp ha).1
              exact ⟨(Finset.mem_filter.mp haSd).1, (heq_all a haSd).1, (heq_all a haSd).2⟩
            · intro x hx y hy
              have hxSd := (Finset.mem_filter.mp hx).1; have hySd := (Finset.mem_filter.mp hy).1
              have hgx : gOf x = g := (Finset.mem_filter.mp hx).2; have hgy : gOf y = g := (Finset.mem_filter.mp hy).2
              have hxZ : (d : ℤ) * (pOf x : ℤ) ^ 2 = (b : ℤ) * (x : ℤ) + 1 := by exact_mod_cast (heq_all x hxSd).1
              have hyZ : (d : ℤ) * (pOf y : ℤ) ^ 2 = (b : ℤ) * (y : ℤ) + 1 := by exact_mod_cast (heq_all y hySd).1
              exact roots_in_class hr_eq hxZ hyZ (by change gOf x = gOf y; omega)
        _ = Keys.card * (key_extra * w d) := by simp
    · change Sd.card ≤ _; rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
  let S_qs := (qs.filter (fun q => decide (q ∣ b))).toFinset
  let T_tail := b.primeFactors \ (prod0.primeFactors ∪ S_qs)
  have hSqs_sub : S_qs ⊆ b.primeFactors := fun q hq => by
    have ⟨hqm, hqb⟩ := List.mem_filter.mp (List.mem_toFinset.mp hq)
    exact Nat.mem_primeFactors.mpr ⟨hqs_pr q hqm, of_decide_eq_true hqb, hb_pos.ne'⟩
  have hprod0_sub : prod0.primeFactors ⊆ b.primeFactors := Nat.primeFactors_mono hprod0_dvd hb_pos.ne'
  have hdisj_pS : Disjoint prod0.primeFactors S_qs := Finset.disjoint_left.mpr fun q h1 h2 => by
    have hqd := (Nat.mem_primeFactors.mp h1).2.1
    have hqm := (List.mem_filter.mp (List.mem_toFinset.mp h2)).1
    exact hdisj q hqm hqd
  have hpf_card : b.primeFactors.card = prod0.primeFactors.card + S_qs.card + T_tail.card := by
    have hsub : prod0.primeFactors ∪ S_qs ⊆ b.primeFactors := Finset.union_subset hprod0_sub hSqs_sub
    have h1 : T_tail.card + (prod0.primeFactors ∪ S_qs).card = b.primeFactors.card :=
      Finset.card_sdiff_add_card_eq_card hsub
    rw [Finset.card_union_of_disjoint hdisj_pS] at h1; omega
  have hprod_Sqs_dvd : prod0 * (∏ q ∈ S_qs, q) ∣ b := by
    have hcop : Nat.Coprime prod0 (∏ q ∈ S_qs, q) :=
      Nat.Coprime.prod_right fun q hq =>
        ((hqs_pr q (List.mem_filter.mp (List.mem_toFinset.mp hq)).1).coprime_iff_not_dvd.mpr
          (hdisj q (List.mem_filter.mp (List.mem_toFinset.mp hq)).1)).symm
    have hS_dvd : (∏ q ∈ S_qs, q) ∣ b := Finset.prod_primes_dvd b
      (fun q hq => (hqs_pr q (List.mem_filter.mp (List.mem_toFinset.mp hq)).1).prime)
      (fun q hq => of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp hq)).2)
    exact hcop.mul_dvd_of_dvd_of_dvd hprod0_dvd hS_dvd
  have hT_dvd : (∏ q ∈ T_tail, q) ∣ b := Finset.prod_primes_dvd b
    (fun q hq => (Nat.mem_primeFactors.mp (Finset.mem_sdiff.mp hq).1).1.prime)
    (fun q hq => (Nat.mem_primeFactors.mp (Finset.mem_sdiff.mp hq).1).2.1)
  have hcop_T : Nat.Coprime (prod0 * ∏ q ∈ S_qs, q) (∏ q ∈ T_tail, q) := by
    apply Nat.Coprime.prod_right; intro q hq
    have ⟨hqb, hqnot⟩ := Finset.mem_sdiff.mp hq
    have hqpr := (Nat.mem_primeFactors.mp hqb).1
    have hqn1 : ¬ q ∣ prod0 := fun hd => hqnot (Finset.mem_union_left _ (Nat.mem_primeFactors.mpr ⟨hqpr, hd, hprod0_pos.ne'⟩))
    have hqn2 : q ∉ S_qs := fun hm => hqnot (Finset.mem_union_right _ hm)
    apply Nat.Coprime.mul_left
    · exact (hqpr.coprime_iff_not_dvd.mpr hqn1).symm
    · apply Nat.Coprime.prod_left; intro r hr
      have hrpr := hqs_pr r (List.mem_filter.mp (List.mem_toFinset.mp hr)).1
      exact (hrpr.coprime_iff_not_dvd.mpr fun hd => by
        rcases hqpr.eq_one_or_self_of_dvd r hd with h1 | heq
        · exact hrpr.ne_one h1
        · exact hqn2 (heq ▸ hr))
  have hall_dvd : (prod0 * ∏ q ∈ S_qs, q) * (∏ q ∈ T_tail, q) ∣ b :=
    hcop_T.mul_dvd_of_dvd_of_dvd hprod_Sqs_dvd hT_dvd
  have hprod_Sqs_pos : 0 < prod0 * ∏ q ∈ S_qs, q :=
    Nat.mul_pos hprod0_pos (Finset.prod_pos fun q hq => (hqs_pr q (List.mem_filter.mp (List.mem_toFinset.mp hq)).1).pos)
  have hT_le_rem : (∏ q ∈ T_tail, q) ≤ N_hi / (prod0 * ∏ q ∈ S_qs, q) := by
    apply (Nat.le_div_iff_mul_le hprod_Sqs_pos).mpr; rw [mul_comm]
    exact le_trans (Nat.le_of_dvd hb_pos hall_dvd) hb_le_hi
  have hrem_lt : N_hi / (prod0 * ∏ q ∈ S_qs, q) < tailList.prod :=
    lt_of_le_of_lt (Nat.div_le_self _ _) htail_prod
  have hT_card : T_tail.card ≤ maxTailOfList tailList (N_hi / (prod0 * ∏ q ∈ S_qs, q)) := by
    apply tail_card_le_maxTail tailList htail_pos htail_ch
    · intro q hq; exact (Nat.mem_primeFactors.mp (Finset.mem_sdiff.mp hq).1).1
    · intro hne q hq
      have ⟨hqb, hqnot⟩ := Finset.mem_sdiff.mp hq
      have ⟨hqpr, hqd, _⟩ := Nat.mem_primeFactors.mp hqb
      have hqn1 : ¬ q ∣ prod0 := fun hd => hqnot (Finset.mem_union_left _ (Nat.mem_primeFactors.mpr ⟨hqpr, hd, hprod0_pos.ne'⟩))
      have hqnqs : q ∉ qs := fun hm => hqnot (Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hm, decide_eq_true hqd⟩)))
      exact htail_cover q hqpr hqd hqn1 hqnqs hne
    · exact hT_le_rem
    · exact hrem_lt
  have hqr := qrTree_sound N_hi tailList w mult_base bound b hb_pos hb_le_hi hN_ne qs prod0 0 D0
    hqs_pr hqs_nd hprod0_dvd hprod0_pos hprod0_no25 hdisj hcheck
  dsimp only at hqr; simp only [zero_add] at hqr
  have hD'_nd : D'.Nodup := hD0_nd.filter _
  have hsum_D' : ∑ d ∈ D'.toFinset, w d = (D'.map w).sum := List.sum_toFinset w hD'_nd
  calc S.card
      ≤ (D'.toFinset.biUnion (fun d => S.filter (fun a => dOf a = d))).card := Finset.card_le_card hS_sub
    _ ≤ ∑ d ∈ D'.toFinset, (S.filter (fun a => dOf a = d)).card := Finset.card_biUnion_le
    _ ≤ ∑ d ∈ D'.toFinset, Keys.card * (key_extra * w d) := Finset.sum_le_sum hSd_le
    _ = Keys.card * key_extra * (∑ d ∈ D'.toFinset, w d) := by
        rw [← Finset.mul_sum]; ring_nf; rw [← Finset.mul_sum]; ring
    _ = Keys.card * key_extra * (D'.map w).sum := by rw [hsum_D']
    _ ≤ mult_base * 2 ^ (S_qs.card + maxTailOfList tailList (N_hi / (prod0 * ∏ q ∈ S_qs, q))) * (D'.map w).sum := by
        apply Nat.mul_le_mul_right
        calc Keys.card * key_extra
            ≤ (if 4 ∣ b then 2 else 1) * 2 ^ b.primeFactors.card * key_extra := Nat.mul_le_mul_right _ hkeys_le
          _ = ((if 4 ∣ b then 2 else 1) * key_extra * 2 ^ prod0.primeFactors.card) * 2 ^ (S_qs.card + T_tail.card) := by
              rw [hpf_card, pow_add, pow_add]; ring
          _ ≤ mult_base * 2 ^ (S_qs.card + maxTailOfList tailList (N_hi / (prod0 * ∏ q ∈ S_qs, q))) :=
              Nat.mul_le_mul hmult (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left hT_card _))
    _ ≤ bound := hqr

lemma fibre_mod25_le_two {N K b d : ℕ} (hb : 0 < b) (hK : K ≤ 48) (hd : 2 ≤ d) (h5 : ¬ 5 ∣ b)
    (T : Finset ℕ) (p : ℕ → ℕ)
    (hdom : ∀ a ∈ T, a ≤ N)
    (heq : ∀ a ∈ T, d * (p a) ^ 2 = b * a + 1)
    (hmod2 : ∀ a ∈ T, (b * a + 1) % 25 = 2)
    (hbig : ∀ a ∈ T, N < K * p a)
    (hdiv : ∀ x ∈ T, ∀ y ∈ T, (b : ℤ) ∣ 2 * ((p y : ℤ) - (p x : ℤ))) :
    T.card ≤ 2 := by
  let T1 := T.filter (fun a => p a % 25 ≤ 12)
  let T2 := T.filter (fun a => ¬ p a % 25 ≤ 12)
  have hpart : T1.card + T2.card = T.card := Finset.card_filter_add_card_filter_not _
  have hone : ∀ (U : Finset ℕ), U ⊆ T → (∀ x ∈ U, ∀ y ∈ U, (p x % 25 ≤ 12) = (p y % 25 ≤ 12)) → U.card ≤ 1 := by
    intro U hUT htag
    apply Finset.card_le_one.mpr
    intro x hx y hy
    by_contra hne
    have hpx_ne : p x ≠ p y := fun hp => by
      have h1 := heq x (hUT hx); have h2 := heq y (hUT hy); rw [hp] at h1
      have : b * x = b * y := by omega
      exact hne (Nat.eq_of_mul_eq_mul_left hb this)
    suffices ∀ u v, u ∈ U → v ∈ U → p u < p v → False by
      rcases lt_or_gt_of_ne hpx_ne with h | h
      · exact this x y hx hy h
      · exact this y x hy hx h
    intro u v hu hv hlt
    have hbuv : b ∣ 2 * (p v - p u) := by
      have hZ := hdiv u (hUT hu) v (hUT hv)
      have hsub : (2 : ℤ) * ((p v : ℤ) - (p u : ℤ)) = ((2 * (p v - p u) : ℕ) : ℤ) := by
        zify [hlt.le]
      rw [hsub] at hZ; exact Int.natCast_dvd_natCast.mp hZ
    have h25uv : 25 ∣ 2 * (p v - p u) := by
      have hmod := root_tag_mod25 (heq u (hUT hu) ▸ hmod2 u (hUT hu)) (heq v (hUT hv) ▸ hmod2 v (hUT hv)) (htag u hu v hv)
      have h25_sub : 25 ∣ p v - p u := Nat.dvd_of_mod_eq_zero (by change p u % 25 = p v % 25 at hmod; omega)
      exact dvd_mul_of_dvd_right h25_sub 2
    have hcop25b : Nat.Coprime 25 b := by
      rw [show (25 : ℕ) = 5 ^ 2 by decide]
      exact (Nat.prime_five.coprime_iff_not_dvd.mpr h5).pow_left 2
    have h25b : 25 * b ∣ 2 * (p v - p u) := hcop25b.mul_dvd_of_dvd_of_dvd h25uv hbuv
    have hmod_25b : 2 * p u ≡ 2 * p v [MOD 25 * b] := by
      obtain ⟨k, hk⟩ := h25b
      have hsub : 2 * p v = 2 * p u + 25 * b * k := by omega
      change (2 * p u) % (25 * b) = (2 * p v) % (25 * b)
      rw [hsub, Nat.add_mul_mod_self_left]
    exact fibre_spacing_mod25 hb hK hd (hdom v (hUT hv)) (heq u (hUT hu)) (heq v (hUT hv))
      (hbig u (hUT hu)) hlt hmod_25b
  have h1 := hone T1 (Finset.filter_subset _ _) (fun x hx y hy => by
    simp [(Finset.mem_filter.mp hx).2, (Finset.mem_filter.mp hy).2])
  have h2 := hone T2 (Finset.filter_subset _ _) (fun x hx y hy => by
    simp [(Finset.mem_filter.mp hx).2, (Finset.mem_filter.mp hy).2])
  omega

lemma fibre_odd_le {N K b d : ℕ} (hN : 0 < N) (hb : 0 < b) (hd : 0 < d) (hodd : ¬ 2 ∣ b)
    (T : Finset ℕ) (p : ℕ → ℕ)
    (hdom : ∀ a ∈ T, a ≤ N) (heq : ∀ a ∈ T, d * (p a) ^ 2 = b * a + 1)
    (hbig : ∀ a ∈ T, N < K * p a) (hdiv : ∀ x ∈ T, ∀ y ∈ T, (b : ℤ) ∣ 2 * ((p y : ℤ) - (p x : ℤ))) :
    T.card ≤ 1 + K / (2 * d) := by
  have hw : K * b ≤ 2 * d * b * (1 + K / (2 * d)) := by
    have h1 : K < (K / (2 * d)) * (2 * d) + 2 * d := Nat.lt_div_mul_add (by omega)
    have h2 : K ≤ 2 * d * (1 + K / (2 * d)) := by nlinarith
    calc K * b ≤ 2 * d * (1 + K / (2 * d)) * b := Nat.mul_le_mul_right b h2
      _ = 2 * d * b * (1 + K / (2 * d)) := by ring
  refine fibre_card_le_general hN hb hd hb hw T p hdom heq hbig (fun x hx y hy hle => ?_)
  have hZ := hdiv x hx y hy
  have hsub : (2 : ℤ) * ((p y : ℤ) - (p x : ℤ)) = ((2 * (p y - p x) : ℕ) : ℤ) := by zify [hle]
  rw [hsub] at hZ
  have hN2 : b ∣ 2 * (p y - p x) := Int.natCast_dvd_natCast.mp hZ
  have hcop : Nat.Coprime b 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr hodd).symm
  exact hcop.dvd_of_dvd_mul_left hN2

lemma fibre_even_le {N K b d : ℕ} (hN : 0 < N) (hb : 0 < b) (hd : 0 < d) (heven : 2 ∣ b)
    (T : Finset ℕ) (p : ℕ → ℕ)
    (hdom : ∀ a ∈ T, a ≤ N) (heq : ∀ a ∈ T, d * (p a) ^ 2 = b * a + 1)
    (hbig : ∀ a ∈ T, N < K * p a) (hdiv : ∀ x ∈ T, ∀ y ∈ T, (b : ℤ) ∣ 2 * ((p y : ℤ) - (p x : ℤ))) :
    T.card ≤ 1 + K / d := by
  have hb2_pos : 0 < b / 2 := by obtain ⟨k, rfl⟩ := heven; omega
  have hb_eq : 2 * (b / 2) = b := Nat.mul_div_cancel' heven
  have hw : K * b ≤ 2 * d * (b / 2) * (1 + K / d) := by
    have h1 : K < (K / d) * d + d := Nat.lt_div_mul_add hd
    have h2 : K ≤ d * (1 + K / d) := by nlinarith
    calc K * b ≤ d * (1 + K / d) * b := Nat.mul_le_mul_right b h2
      _ = d * (2 * (b / 2)) * (1 + K / d) := by rw [hb_eq]; ring
      _ = 2 * d * (b / 2) * (1 + K / d) := by ring
  refine fibre_card_le_general hN hb hd hb2_pos hw T p hdom heq hbig (fun x hx y hy hle => ?_)
  have hZ := hdiv x hx y hy
  have hsub : (2 : ℤ) * ((p y : ℤ) - (p x : ℤ)) = ((2 * (p y - p x) : ℕ) : ℤ) := by zify [hle]
  rw [hsub] at hZ
  have hN2 : 2 * (b / 2) ∣ 2 * (p y - p x) := by rw [hb_eq]; exact Int.natCast_dvd_natCast.mp hZ
  exact (Nat.mul_dvd_mul_iff_left (by decide)).mp hN2

lemma D_sqf_40_nd : D_sqf_40.Nodup := (List.nodup_range (n := 1601)).filter _
lemma D_sqf_48_nd : D_sqf_48.Nodup := (List.nodup_range (n := 2305)).filter _
lemma D_mod25_40_nd : D_mod25_40.Nodup := (List.nodup_range (n := 1601)).filter _
lemma D_mod25_48_nd : D_mod25_48.Nodup := (List.nodup_range (n := 2305)).filter _

lemma mem_D_sqf_of_div {K d : ℕ} (hK : K = 40 ∨ K = 48) (hd1 : 1 ≤ d) (hdle : d ≤ K * K) (hsq : Squarefree d) :
    (K = 40 → d ∈ D_sqf_40) ∧ (K = 48 → d ∈ D_sqf_48) := by
  refine ⟨fun h40 => ?_, fun h48 => ?_⟩
  · subst h40; exact List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), by simp [hd1, isSqfreeBool_of_sqfree hsq]⟩
  · subst h48; exact List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), by simp [hd1, isSqfreeBool_of_sqfree hsq]⟩

lemma mem_D_mod25_of_div {K d p : ℕ} (hK : K = 40 ∨ K = 48) (hd1 : 1 ≤ d) (hdle : d ≤ K * K)
    (hsq : Squarefree d) (hmod2 : (d * p ^ 2) % 25 = 2) :
    (K = 40 → d ∈ D_mod25_40) ∧ (K = 48 → d ∈ D_mod25_48) := by
  have hd5 := mod25_div_rem hmod2
  refine ⟨fun h40 => ?_, fun h48 => ?_⟩
  · subst h40; refine List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq]
    exact ⟨⟨hd1, hd5⟩, isSqfreeBool_of_sqfree hsq⟩
  · subst h48; refine List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq]
    exact ⟨⟨hd1, hd5⟩, isSqfreeBool_of_sqfree hsq⟩

lemma prime_cover_helper {q bound : ℕ} (L : List ℕ) (hq : q.Prime) (hnot : q ∉ L)
    (hchk : ∀ n : Fin bound, n.val.Prime → n.val ∈ L) : bound ≤ q := by
  by_contra hlt; push Not at hlt
  exact hnot (hchk ⟨q, hlt⟩ hq)

lemma large_mod25_cop_impl {N K b : ℕ} (S : Finset ℕ) (hNlo : 5000000 < N) (hNhi : N < 160000000)
    (hb : b ∈ Icc 1 N) (h2b : ¬ 2 ∣ b) (h3b : ¬ 3 ∣ b) (h5b : ¬ 5 ∣ b)
    (hS : ∀ a ∈ S, a ∈ Icc 1 N ∧ (a * b + 1) % 25 = 2 ∧
      (∃ p, p.Prime ∧ N < K * p ∧ p * p ∣ a * b + 1) ∧
      (∀ q, q.Prime → K * q ≤ N → ¬ q * q ∣ a * b + 1)) :
    (N ≤ 10000000 → K = 40 → S.card ≤ 6528) ∧
    (N ≤ 40000000 → K = 40 → S.card ≤ 13024) ∧
    (K = 48 → S.card ≤ 37440) := by
  have hb_pos : 0 < b := (Finset.mem_Icc.mp hb).1
  have hb_le : b ≤ N := (Finset.mem_Icc.mp hb).2
  have h4b : ¬ 4 ∣ b := fun h => h2b (dvd_trans ⟨2, rfl⟩ h)
  have hS' : ∀ a ∈ S, a ∈ Icc 1 N ∧ (∃ p, p.Prime ∧ N < K * p ∧ p * p ∣ b * a + 1) ∧
      (∀ q, q.Prime → K * q ≤ N → ¬ q * q ∣ b * a + 1) := fun a ha => by
    have ⟨h1, _, h3, h4⟩ := hS a ha; simpa [mul_comm b a] using And.intro h1 (And.intro h3 h4)
  have hDmem_base : ∀ (K0 : ℕ), K = K0 → (K0 = 40 ∨ K0 = 48) →
      ∀ a ∈ S, ∀ p : ℕ, p.Prime → N < K * p → p * p ∣ b * a + 1 →
      1 ≤ (b * a + 1) / (p * p) ∧ (b * a + 1) / (p * p) ≤ K0 * K0 ∧
      Squarefree ((b * a + 1) / (p * p)) ∧ (((b * a + 1) / (p * p)) * p ^ 2) % 25 = 2 := by
    intro K0 hKeq hK4048 a ha p _ hbig hpd
    have hdiv := div_sqfree_and_bound (by rcases hK4048 with rfl | rfl <;> omega)
      (Finset.mem_Icc.mp (hS a ha).1).2 hb_le (hKeq ▸ hbig) hpd (by simpa [hKeq, mul_comm b a] using (hS a ha).2.2.2)
    exact ⟨hdiv.1, hdiv.2.1, hdiv.2.2.1, by rw [hdiv.2.2.2, mul_comm b a]; exact (hS a ha).2.1⟩
  have hfib_base : ∀ (K0 : ℕ), K = K0 → K0 ≤ 48 → ∀ d, (d % 5 = 2 ∨ d % 5 = 3) →
      ∀ (T : Finset ℕ) (p : ℕ → ℕ),
      (∀ a ∈ T, a ∈ S ∧ d * (p a) ^ 2 = b * a + 1 ∧ N < K * p a) →
      (∀ x ∈ T, ∀ y ∈ T, (b : ℤ) ∣ 2 * ((p y : ℤ) - (p x : ℤ))) → T.card ≤ 2 * 1 := by
    intro K0 hKeq hK48 d hd5 T p hT hdiv
    have hd2 : 2 ≤ d := by omega
    simpa using fibre_mod25_le_two hb_pos hK48 hd2 h5b T p
      (fun a ha => (Finset.mem_Icc.mp (hS a (hT a ha).1).1).2)
      (fun a ha => (hT a ha).2.1)
      (fun a ha => by rw [mul_comm b a]; exact (hS a (hT a ha).1).2.1)
      (fun a ha => hKeq ▸ (hT a ha).2.2) hdiv
  refine ⟨fun h10 hK => ?_, fun h40 hK => ?_, fun hK => ?_⟩
  · refine large_prime_qr_master (K := 40) (N_hi := 10000000) (prod0 := 1) (mult_base := 2) (key_extra := 2)
      [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47] [53, 59, 61, 67] D_mod25_40 (fun _ => 1)
      (by omega) h10 (fun heq => by subst heq; exact ⟨400000, by norm_num⟩) hb
      (by decide) (by decide) (one_dvd b) (by decide) (by decide) (by decide)
      (by decide) prime_chain_53 (fun q hq hqb _ hnot _ => by
        have hchk : ∀ n : Fin 53, n.val.Prime → n.val ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47] : List ℕ) := by decide +kernel
        exact prime_cover_helper _ hq (fun hm => by
          rcases List.mem_cons.mp hm with rfl | hm1
          · exact h2b hqb
          · rcases List.mem_cons.mp hm1 with rfl | hm2
            · exact h3b hqb
            · rcases List.mem_cons.mp hm2 with rfl | hr
              · exact h5b hqb
              · exact hnot hr) hchk)
      (by decide) D_mod25_40_nd (by simp [h4b]) cert_ib_cop_10M S (hK ▸ hS')
      (fun a ha p hp hbig hpd => by
        have h := hDmem_base 40 hK (Or.inl rfl) a ha p hp (hK ▸ hbig) hpd
        exact (mem_D_mod25_of_div (Or.inl rfl) h.1 h.2.1 h.2.2.1 h.2.2.2).1 rfl)
      (fun d hd T p hT hdiv => hfib_base 40 hK (by decide) d (by
        have := (List.mem_filter.mp hd).2; simp at this; exact this.1.2) T p
        (fun a ha => ⟨(hT a ha).1, (hT a ha).2.1, hK ▸ (hT a ha).2.2⟩) hdiv)
  · refine large_prime_qr_master (K := 40) (N_hi := 40000000) (prod0 := 1) (mult_base := 2) (key_extra := 2)
      [7, 11, 13, 17, 19, 23, 29, 31] [37, 41, 43, 47, 53] D_mod25_40 (fun _ => 1)
      (by omega) h40 (fun heq => by subst heq; exact ⟨1600000, by norm_num⟩) hb
      (by decide) (by decide) (one_dvd b) (by decide) (by decide) (by decide)
      (by decide) prime_chain_37 (fun q hq hqb _ hnot _ => by
        have hchk : ∀ n : Fin 37, n.val.Prime → n.val ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ) := by decide +kernel
        exact prime_cover_helper _ hq (fun hm => by
          rcases List.mem_cons.mp hm with rfl | hm1
          · exact h2b hqb
          · rcases List.mem_cons.mp hm1 with rfl | hm2
            · exact h3b hqb
            · rcases List.mem_cons.mp hm2 with rfl | hr
              · exact h5b hqb
              · exact hnot hr) hchk)
      (by decide) D_mod25_40_nd (by simp [h4b]) cert_ib_cop_40M S (hK ▸ hS')
      (fun a ha p hp hbig hpd => by
        have h := hDmem_base 40 hK (Or.inl rfl) a ha p hp (hK ▸ hbig) hpd
        exact (mem_D_mod25_of_div (Or.inl rfl) h.1 h.2.1 h.2.2.1 h.2.2.2).1 rfl)
      (fun d hd T p hT hdiv => hfib_base 40 hK (by decide) d (by
        have := (List.mem_filter.mp hd).2; simp at this; exact this.1.2) T p
        (fun a ha => ⟨(hT a ha).1, (hT a ha).2.1, hK ▸ (hT a ha).2.2⟩) hdiv)
  · refine large_prime_qr_master (K := 48) (N_hi := 160000000) (prod0 := 1) (mult_base := 2) (key_extra := 2)
      [7, 11, 13, 17, 19, 23] [29, 31, 37, 41, 43, 47] D_mod25_48 (fun _ => 1)
      (by omega) hNhi.le (fun heq => by subst heq; exact ⟨6400000, by norm_num⟩) hb
      (by decide) (by decide) (one_dvd b) (by decide) (by decide) (by decide)
      (by decide) prime_chain_29 (fun q hq hqb _ hnot _ => by
        have hchk : ∀ n : Fin 29, n.val.Prime → n.val ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23] : List ℕ) := by decide +kernel
        exact prime_cover_helper _ hq (fun hm => by
          rcases List.mem_cons.mp hm with rfl | hm1
          · exact h2b hqb
          · rcases List.mem_cons.mp hm1 with rfl | hm2
            · exact h3b hqb
            · rcases List.mem_cons.mp hm2 with rfl | hr
              · exact h5b hqb
              · exact hnot hr) hchk)
      (by decide) D_mod25_48_nd (by simp [h4b]) cert_ib_cop_160M S (hK ▸ hS')
      (fun a ha p hp hbig hpd => by
        have h := hDmem_base 48 hK (Or.inr rfl) a ha p hp (hK ▸ hbig) hpd
        exact (mem_D_mod25_of_div (Or.inr rfl) h.1 h.2.1 h.2.2.1 h.2.2.2).2 rfl)
      (fun d hd T p hT hdiv => hfib_base 48 hK (by decide) d (by
        have := (List.mem_filter.mp hd).2; simp at this; exact this.1.2) T p
        (fun a ha => ⟨(hT a ha).1, (hT a ha).2.1, hK ▸ (hT a ha).2.2⟩) hdiv)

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
        (by decide) (D_mod25_40_nd.filter _) (by simp [h4b]) cert_ib_even4_10M S (hK ▸ hS')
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
        (by decide) (D_mod25_40_nd.filter _) (by simp [h4b]) cert_ib_even2_10M S (hK ▸ hS')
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
        (by decide) (D_mod25_40_nd.filter _) (by simp [h4b]) cert_ib_even4_40M S (hK ▸ hS')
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
        (by decide) (D_mod25_40_nd.filter _) (by simp [h4b]) cert_ib_even2_40M S (hK ▸ hS')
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
        (by decide) (D_mod25_48_nd.filter _) (by simp [h4b]) cert_ib_even4_160M S (hK ▸ hS')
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
        (by decide) (D_mod25_48_nd.filter _) (by simp [h4b]) cert_ib_even2_160M S (hK ▸ hS')
        (fun a ha p hp hbig hpd => by
          have h := hDmem_base 48 hK (Or.inr rfl) a ha p hp (hK ▸ hbig) hpd
          exact List.mem_filter.mpr ⟨(mem_D_mod25_of_div (Or.inr rfl) h.1 h.2.1 h.2.2.1 h.2.2.2.1).2 rfl, by simp [h.2.2.2.2.1]⟩)
        (fun d hd T p hT hdiv => hfib_base 48 hK (by decide) d (by
          have := (List.mem_filter.mp (List.mem_filter.mp hd).1).2; simp at this; exact this.1.2) T p
          (fun a ha => ⟨(hT a ha).1, (hT a ha).2.1, hK ▸ (hT a ha).2.2⟩) hdiv)

lemma large_mod25_div3_impl {N K b : ℕ} (S : Finset ℕ) (hNlo : 5000000 < N) (hNhi : N < 160000000)
    (hb : b ∈ Icc 1 N) (h2b : ¬ 2 ∣ b) (h3b : 3 ∣ b) (h5b : ¬ 5 ∣ b)
    (hS : ∀ a ∈ S, a ∈ Icc 1 N ∧ (a * b + 1) % 25 = 2 ∧
      (∃ p, p.Prime ∧ N < K * p ∧ p * p ∣ a * b + 1) ∧
      (∀ q, q.Prime → K * q ≤ N → ¬ q * q ∣ a * b + 1)) :
    (N ≤ 10000000 → K = 40 → S.card ≤ 4928) ∧
    (N ≤ 40000000 → K = 40 → S.card ≤ 10112) ∧
    (K = 48 → S.card ≤ 28288) := by
  have hb_pos : 0 < b := (Finset.mem_Icc.mp hb).1
  have hb_le : b ≤ N := (Finset.mem_Icc.mp hb).2
  have h4b : ¬ 4 ∣ b := fun h => h2b (dvd_trans ⟨2, rfl⟩ h)
  have hS' : ∀ a ∈ S, a ∈ Icc 1 N ∧ (∃ p, p.Prime ∧ N < K * p ∧ p * p ∣ b * a + 1) ∧
      (∀ q, q.Prime → K * q ≤ N → ¬ q * q ∣ b * a + 1) := fun a ha => by
    have ⟨h1, _, h3, h4⟩ := hS a ha; simpa [mul_comm b a] using And.intro h1 (And.intro h3 h4)
  have hDmem_base : ∀ (K0 : ℕ), K = K0 → (K0 = 40 ∨ K0 = 48) →
      ∀ a ∈ S, ∀ p : ℕ, p.Prime → N < K * p → p * p ∣ b * a + 1 →
      1 ≤ (b * a + 1) / (p * p) ∧ (b * a + 1) / (p * p) ≤ K0 * K0 ∧
      Squarefree ((b * a + 1) / (p * p)) ∧ (((b * a + 1) / (p * p)) * p ^ 2) % 25 = 2 ∧
      ((b * a + 1) / (p * p)) % 3 = 1 := by
    intro K0 hKeq hK4048 a ha p _ hbig hpd
    have hdiv := div_sqfree_and_bound (by rcases hK4048 with rfl | rfl <;> omega)
      (Finset.mem_Icc.mp (hS a ha).1).2 hb_le (hKeq ▸ hbig) hpd (by simpa [hKeq, mul_comm b a] using (hS a ha).2.2.2)
    have hqr3 := isQRBool_of_eq Nat.prime_three h3b hdiv.2.2.2
    have hqr3' : ((b * a + 1) / (p * p)) % 3 ≠ 0 ∧ (((b * a + 1) / (p * p)) % 3) ^ 1 % 3 = 1 := by
      simpa [isQRBool] using hqr3
    have hd3 : ((b * a + 1) / (p * p)) % 3 = 1 := by
      have h2 := hqr3'.2; rwa [pow_one, Nat.mod_mod] at h2
    exact ⟨hdiv.1, hdiv.2.1, hdiv.2.2.1, by rw [hdiv.2.2.2, mul_comm b a]; exact (hS a ha).2.1, hd3⟩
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
  · refine large_prime_qr_master (K := 40) (N_hi := 10000000) (prod0 := 3) (mult_base := 4) (key_extra := 2)
      [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47] [53, 59, 61, 67]
      (D_mod25_40.filter (fun d => d % 3 == 1)) (fun _ => 1)
      (by omega) h10 (fun heq => by subst heq; exact ⟨400000, by norm_num⟩) hb
      (by decide) (by decide) h3b (by decide) (by decide) (by decide)
      (by decide) prime_chain_53 (fun q hq hqb hqn3 hnot _ => by
        have hchk : ∀ n : Fin 53, n.val.Prime → n.val ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47] : List ℕ) := by decide +kernel
        exact prime_cover_helper _ hq (fun hm => by
          rcases List.mem_cons.mp hm with rfl | hm1
          · exact h2b hqb
          · rcases List.mem_cons.mp hm1 with rfl | hm2
            · exact hqn3 (dvd_refl 3)
            · rcases List.mem_cons.mp hm2 with rfl | hr
              · exact h5b hqb
              · exact hnot hr) hchk)
      (by decide) (D_mod25_40_nd.filter _) (by simp [h4b]) cert_ib_div3_10M S (hK ▸ hS')
      (fun a ha p hp hbig hpd => by
        have h := hDmem_base 40 hK (Or.inl rfl) a ha p hp (hK ▸ hbig) hpd
        exact List.mem_filter.mpr ⟨(mem_D_mod25_of_div (Or.inl rfl) h.1 h.2.1 h.2.2.1 h.2.2.2.1).1 rfl, by simp [h.2.2.2.2]⟩)
      (fun d hd T p hT hdiv => hfib_base 40 hK (by decide) d (by
        have := (List.mem_filter.mp (List.mem_filter.mp hd).1).2; simp at this; exact this.1.2) T p
        (fun a ha => ⟨(hT a ha).1, (hT a ha).2.1, hK ▸ (hT a ha).2.2⟩) hdiv)
  · refine large_prime_qr_master (K := 40) (N_hi := 40000000) (prod0 := 3) (mult_base := 4) (key_extra := 2)
      [7, 11, 13, 17, 19, 23, 29, 31] [37, 41, 43, 47, 53]
      (D_mod25_40.filter (fun d => d % 3 == 1)) (fun _ => 1)
      (by omega) h40 (fun heq => by subst heq; exact ⟨1600000, by norm_num⟩) hb
      (by decide) (by decide) h3b (by decide) (by decide) (by decide)
      (by decide) prime_chain_37 (fun q hq hqb hqn3 hnot _ => by
        have hchk : ∀ n : Fin 37, n.val.Prime → n.val ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ) := by decide +kernel
        exact prime_cover_helper _ hq (fun hm => by
          rcases List.mem_cons.mp hm with rfl | hm1
          · exact h2b hqb
          · rcases List.mem_cons.mp hm1 with rfl | hm2
            · exact hqn3 (dvd_refl 3)
            · rcases List.mem_cons.mp hm2 with rfl | hr
              · exact h5b hqb
              · exact hnot hr) hchk)
      (by decide) (D_mod25_40_nd.filter _) (by simp [h4b]) cert_ib_div3_40M S (hK ▸ hS')
      (fun a ha p hp hbig hpd => by
        have h := hDmem_base 40 hK (Or.inl rfl) a ha p hp (hK ▸ hbig) hpd
        exact List.mem_filter.mpr ⟨(mem_D_mod25_of_div (Or.inl rfl) h.1 h.2.1 h.2.2.1 h.2.2.2.1).1 rfl, by simp [h.2.2.2.2]⟩)
      (fun d hd T p hT hdiv => hfib_base 40 hK (by decide) d (by
        have := (List.mem_filter.mp (List.mem_filter.mp hd).1).2; simp at this; exact this.1.2) T p
        (fun a ha => ⟨(hT a ha).1, (hT a ha).2.1, hK ▸ (hT a ha).2.2⟩) hdiv)
  · refine large_prime_qr_master (K := 48) (N_hi := 160000000) (prod0 := 3) (mult_base := 4) (key_extra := 2)
      [7, 11, 13, 17, 19, 23] [29, 31, 37, 41, 43, 47]
      (D_mod25_48.filter (fun d => d % 3 == 1)) (fun _ => 1)
      (by omega) hNhi.le (fun heq => by subst heq; exact ⟨6400000, by norm_num⟩) hb
      (by decide) (by decide) h3b (by decide) (by decide) (by decide)
      (by decide) prime_chain_29 (fun q hq hqb hqn3 hnot _ => by
        have hchk : ∀ n : Fin 29, n.val.Prime → n.val ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23] : List ℕ) := by decide +kernel
        exact prime_cover_helper _ hq (fun hm => by
          rcases List.mem_cons.mp hm with rfl | hm1
          · exact h2b hqb
          · rcases List.mem_cons.mp hm1 with rfl | hm2
            · exact hqn3 (dvd_refl 3)
            · rcases List.mem_cons.mp hm2 with rfl | hr
              · exact h5b hqb
              · exact hnot hr) hchk)
      (by decide) (D_mod25_48_nd.filter _) (by simp [h4b]) cert_ib_div3_160M S (hK ▸ hS')
      (fun a ha p hp hbig hpd => by
        have h := hDmem_base 48 hK (Or.inr rfl) a ha p hp (hK ▸ hbig) hpd
        exact List.mem_filter.mpr ⟨(mem_D_mod25_of_div (Or.inr rfl) h.1 h.2.1 h.2.2.1 h.2.2.2.1).2 rfl, by simp [h.2.2.2.2]⟩)
      (fun d hd T p hT hdiv => hfib_base 48 hK (by decide) d (by
        have := (List.mem_filter.mp (List.mem_filter.mp hd).1).2; simp at this; exact this.1.2) T p
        (fun a ha => ⟨(hT a ha).1, (hT a ha).2.1, hK ▸ (hT a ha).2.2⟩) hdiv)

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
      (by decide) D_sqf_40_nd (by simp [h4b]) cert_gen_odd_10M S (hK ▸ hS')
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
      (by decide) D_sqf_40_nd (by simp [h4b]) cert_gen_odd_40M S (hK ▸ hS')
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
      (by decide) D_sqf_48_nd (by simp [h4b]) cert_gen_odd_160M S (hK ▸ hS')
      (fun a ha p _ hbig hpd => by
        have hdiv := div_sqfree_and_bound (K := 48) (by omega) (Finset.mem_Icc.mp (hS a ha).1).2 hb_le hbig hpd
          (by simpa [hK, mul_comm b a] using (hS a ha).2.2)
        exact (mem_D_sqf_of_div (Or.inr rfl) hdiv.1 hdiv.2.1 hdiv.2.2.1).2 rfl)
      (fun d hd T p hT hdiv => by
        have hd1 : 0 < d := by have := (List.mem_filter.mp hd).2; simp at this; omega
        simpa using fibre_odd_le (by omega) hb_pos hd1 h2b T p
          (fun a ha => (Finset.mem_Icc.mp (hS a (hT a ha).1).1).2)
          (fun a ha => (hT a ha).2.1) (fun a ha => (hT a ha).2.2) hdiv)

lemma large_any_even_impl {N K b : ℕ} (S : Finset ℕ) (hNlo : 5000000 < N) (hNhi : N < 160000000)
    (hb : b ∈ Icc 1 N) (h2b : 2 ∣ b)
    (hS : ∀ a ∈ S, a ∈ Icc 1 N ∧
      (∃ p, p.Prime ∧ N < K * p ∧ p * p ∣ a * b + 1) ∧
      (∀ q, q.Prime → K * q ≤ N → ¬ q * q ∣ a * b + 1)) :
    (N ≤ 10000000 → K = 40 → S.card ≤ 12416) ∧
    (N ≤ 40000000 → K = 40 → S.card ≤ 24320) ∧
    (K = 48 → S.card ≤ 66496) := by
  have hb_pos : 0 < b := (Finset.mem_Icc.mp hb).1
  have hb_le : b ≤ N := (Finset.mem_Icc.mp hb).2
  have hS' : ∀ a ∈ S, a ∈ Icc 1 N ∧ (∃ p, p.Prime ∧ N < K * p ∧ p * p ∣ b * a + 1) ∧
      (∀ q, q.Prime → K * q ≤ N → ¬ q * q ∣ b * a + 1) := fun a ha => by
    have ⟨h1, h3, h4⟩ := hS a ha; simpa [mul_comm b a] using And.intro h1 (And.intro h3 h4)
  have hDmem_base : ∀ (K0 : ℕ), K = K0 → (K0 = 40 ∨ K0 = 48) →
      ∀ a ∈ S, ∀ p : ℕ, p.Prime → N < K * p → p * p ∣ b * a + 1 →
      1 ≤ (b * a + 1) / (p * p) ∧ (b * a + 1) / (p * p) ≤ K0 * K0 ∧
      Squarefree ((b * a + 1) / (p * p)) ∧
      ((b * a + 1) / (p * p)) % 2 = 1 ∧ (4 ∣ b → ((b * a + 1) / (p * p)) % 4 = 1) := by
    intro K0 hKeq hK4048 a ha p hp hbig hpd
    have hdiv := div_sqfree_and_bound (by rcases hK4048 with rfl | rfl <;> omega)
      (Finset.mem_Icc.mp (hS a ha).1).2 hb_le (hKeq ▸ hbig) hpd (by simpa [hKeq, mul_comm b a] using (hS a ha).2.2)
    have hqr2 := isQRBool_of_eq Nat.prime_two h2b hdiv.2.2.2
    simp only [isQRBool, beq_self_eq_true, ↓reduceIte, beq_iff_eq] at hqr2
    have hp2 : 2 < p := by subst hKeq; rcases hK4048 with rfl | rfl <;> omega
    exact ⟨hdiv.1, hdiv.2.1, hdiv.2.2.1, hqr2, fun h4 => div_mod4_eq_one_of_four_dvd h4 hp hp2 hdiv.2.2.2⟩
  refine ⟨fun h10 hK => ?_, fun h40 hK => ?_, fun hK => ?_⟩
  · by_cases h4b : 4 ∣ b
    · refine large_prime_qr_master (K := 40) (N_hi := 10000000) (prod0 := 4) (mult_base := 4) (key_extra := 1)
        [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47] [53, 59, 61, 67]
        (D_sqf_40.filter (fun d => d % 4 == 1)) (fun d => 1 + 40 / d)
        (by omega) h10 (fun heq => by subst heq; exact ⟨400000, by norm_num⟩) hb
        (by decide) (by decide) h4b (by decide) (by decide) (by decide)
        (by decide) prime_chain_53 (fun q hq _ hqn4 hnot _ => by
          have hchk : ∀ n : Fin 53, n.val.Prime → n.val ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47] : List ℕ) := by decide +kernel
          exact prime_cover_helper _ hq (fun hm => by
            rcases List.mem_cons.mp hm with rfl | hr
            · exact hqn4 (by decide)
            · exact hnot hr) hchk)
        (by decide) (D_sqf_40_nd.filter _) (by simp [h4b]) cert_gen_even4_10M S (hK ▸ hS')
        (fun a ha p hp hbig hpd => by
          have h := hDmem_base 40 hK (Or.inl rfl) a ha p hp (hK ▸ hbig) hpd
          exact List.mem_filter.mpr ⟨(mem_D_sqf_of_div (Or.inl rfl) h.1 h.2.1 h.2.2.1).1 rfl, by simp [h.2.2.2.2 h4b]⟩)
        (fun d hd T p hT hdiv => by
          have hd1 : 0 < d := by have := (List.mem_filter.mp (List.mem_filter.mp hd).1).2; simp at this; omega
          simpa using fibre_even_le (by omega) hb_pos hd1 h2b T p
            (fun a ha => (Finset.mem_Icc.mp (hS a (hT a ha).1).1).2)
            (fun a ha => (hT a ha).2.1) (fun a ha => (hT a ha).2.2) hdiv)
    · refine le_trans (large_prime_qr_master (K := 40) (N_hi := 10000000) (prod0 := 2) (mult_base := 2) (key_extra := 1)
        [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47] [53, 59, 61, 67]
        (D_sqf_40.filter (fun d => d % 2 == 1)) (fun d => 1 + 40 / d)
        (by omega) h10 (fun heq => by subst heq; exact ⟨400000, by norm_num⟩) hb
        (by decide) (by decide) h2b (by decide) (by decide) (by decide)
        (by decide) prime_chain_53 (fun q hq _ hqn2 hnot _ => by
          have hchk : ∀ n : Fin 53, n.val.Prime → n.val ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47] : List ℕ) := by decide +kernel
          exact prime_cover_helper _ hq (fun hm => by
            rcases List.mem_cons.mp hm with rfl | hr
            · exact hqn2 (by decide)
            · exact hnot hr) hchk)
        (by decide) (D_sqf_40_nd.filter _) (by simp [h4b]) cert_gen_even2_10M S (hK ▸ hS')
        (fun a ha p hp hbig hpd => by
          have h := hDmem_base 40 hK (Or.inl rfl) a ha p hp (hK ▸ hbig) hpd
          exact List.mem_filter.mpr ⟨(mem_D_sqf_of_div (Or.inl rfl) h.1 h.2.1 h.2.2.1).1 rfl, by simp [h.2.2.2.1]⟩)
        (fun d hd T p hT hdiv => by
          have hd1 : 0 < d := by have := (List.mem_filter.mp (List.mem_filter.mp hd).1).2; simp at this; omega
          simpa using fibre_even_le (by omega) hb_pos hd1 h2b T p
            (fun a ha => (Finset.mem_Icc.mp (hS a (hT a ha).1).1).2)
            (fun a ha => (hT a ha).2.1) (fun a ha => (hT a ha).2.2) hdiv)) (by decide)
  · by_cases h4b : 4 ∣ b
    · refine large_prime_qr_master (K := 40) (N_hi := 40000000) (prod0 := 4) (mult_base := 4) (key_extra := 1)
        [3, 5, 7, 11, 13, 17, 19, 23, 29, 31] [37, 41, 43, 47, 53]
        (D_sqf_40.filter (fun d => d % 4 == 1)) (fun d => 1 + 40 / d)
        (by omega) h40 (fun heq => by subst heq; exact ⟨1600000, by norm_num⟩) hb
        (by decide) (by decide) h4b (by decide) (by decide) (by decide)
        (by decide) prime_chain_37 (fun q hq _ hqn4 hnot _ => by
          have hchk : ∀ n : Fin 37, n.val.Prime → n.val ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ) := by decide +kernel
          exact prime_cover_helper _ hq (fun hm => by
            rcases List.mem_cons.mp hm with rfl | hr
            · exact hqn4 (by decide)
            · exact hnot hr) hchk)
        (by decide) (D_sqf_40_nd.filter _) (by simp [h4b]) cert_gen_even4_40M S (hK ▸ hS')
        (fun a ha p hp hbig hpd => by
          have h := hDmem_base 40 hK (Or.inl rfl) a ha p hp (hK ▸ hbig) hpd
          exact List.mem_filter.mpr ⟨(mem_D_sqf_of_div (Or.inl rfl) h.1 h.2.1 h.2.2.1).1 rfl, by simp [h.2.2.2.2 h4b]⟩)
        (fun d hd T p hT hdiv => by
          have hd1 : 0 < d := by have := (List.mem_filter.mp (List.mem_filter.mp hd).1).2; simp at this; omega
          simpa using fibre_even_le (by omega) hb_pos hd1 h2b T p
            (fun a ha => (Finset.mem_Icc.mp (hS a (hT a ha).1).1).2)
            (fun a ha => (hT a ha).2.1) (fun a ha => (hT a ha).2.2) hdiv)
    · refine le_trans (large_prime_qr_master (K := 40) (N_hi := 40000000) (prod0 := 2) (mult_base := 2) (key_extra := 1)
        [3, 5, 7, 11, 13, 17, 19, 23, 29, 31] [37, 41, 43, 47, 53]
        (D_sqf_40.filter (fun d => d % 2 == 1)) (fun d => 1 + 40 / d)
        (by omega) h40 (fun heq => by subst heq; exact ⟨1600000, by norm_num⟩) hb
        (by decide) (by decide) h2b (by decide) (by decide) (by decide)
        (by decide) prime_chain_37 (fun q hq _ hqn2 hnot _ => by
          have hchk : ∀ n : Fin 37, n.val.Prime → n.val ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ) := by decide +kernel
          exact prime_cover_helper _ hq (fun hm => by
            rcases List.mem_cons.mp hm with rfl | hr
            · exact hqn2 (by decide)
            · exact hnot hr) hchk)
        (by decide) (D_sqf_40_nd.filter _) (by simp [h4b]) cert_gen_even2_40M S (hK ▸ hS')
        (fun a ha p hp hbig hpd => by
          have h := hDmem_base 40 hK (Or.inl rfl) a ha p hp (hK ▸ hbig) hpd
          exact List.mem_filter.mpr ⟨(mem_D_sqf_of_div (Or.inl rfl) h.1 h.2.1 h.2.2.1).1 rfl, by simp [h.2.2.2.1]⟩)
        (fun d hd T p hT hdiv => by
          have hd1 : 0 < d := by have := (List.mem_filter.mp (List.mem_filter.mp hd).1).2; simp at this; omega
          simpa using fibre_even_le (by omega) hb_pos hd1 h2b T p
            (fun a ha => (Finset.mem_Icc.mp (hS a (hT a ha).1).1).2)
            (fun a ha => (hT a ha).2.1) (fun a ha => (hT a ha).2.2) hdiv)) (by decide)
  · by_cases h4b : 4 ∣ b
    · refine le_trans (large_prime_qr_master (K := 48) (N_hi := 160000000) (prod0 := 4) (mult_base := 4) (key_extra := 1)
        [3, 5, 7, 11, 13, 17, 19, 23] [29, 31, 37, 41, 43, 47]
        (D_sqf_48.filter (fun d => d % 4 == 1)) (fun d => 1 + 48 / d)
        (by omega) hNhi.le (fun heq => by subst heq; exact ⟨6400000, by norm_num⟩) hb
        (by decide) (by decide) h4b (by decide) (by decide) (by decide)
        (by decide) prime_chain_29 (fun q hq _ hqn4 hnot _ => by
          have hchk : ∀ n : Fin 29, n.val.Prime → n.val ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23] : List ℕ) := by decide +kernel
          exact prime_cover_helper _ hq (fun hm => by
            rcases List.mem_cons.mp hm with rfl | hr
            · exact hqn4 (by decide)
            · exact hnot hr) hchk)
        (by decide) (D_sqf_48_nd.filter _) (by simp [h4b]) cert_gen_even4_160M S (hK ▸ hS')
        (fun a ha p hp hbig hpd => by
          have h := hDmem_base 48 hK (Or.inr rfl) a ha p hp (hK ▸ hbig) hpd
          exact List.mem_filter.mpr ⟨(mem_D_sqf_of_div (Or.inr rfl) h.1 h.2.1 h.2.2.1).2 rfl, by simp [h.2.2.2.2 h4b]⟩)
        (fun d hd T p hT hdiv => by
          have hd1 : 0 < d := by have := (List.mem_filter.mp (List.mem_filter.mp hd).1).2; simp at this; omega
          simpa using fibre_even_le (by omega) hb_pos hd1 h2b T p
            (fun a ha => (Finset.mem_Icc.mp (hS a (hT a ha).1).1).2)
            (fun a ha => (hT a ha).2.1) (fun a ha => (hT a ha).2.2) hdiv)) (by decide)
    · refine large_prime_qr_master (K := 48) (N_hi := 160000000) (prod0 := 2) (mult_base := 2) (key_extra := 1)
        [3, 5, 7, 11, 13, 17, 19, 23] [29, 31, 37, 41, 43, 47]
        (D_sqf_48.filter (fun d => d % 2 == 1)) (fun d => 1 + 48 / d)
        (by omega) hNhi.le (fun heq => by subst heq; exact ⟨6400000, by norm_num⟩) hb
        (by decide) (by decide) h2b (by decide) (by decide) (by decide)
        (by decide) prime_chain_29 (fun q hq _ hqn2 hnot _ => by
          have hchk : ∀ n : Fin 29, n.val.Prime → n.val ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23] : List ℕ) := by decide +kernel
          exact prime_cover_helper _ hq (fun hm => by
            rcases List.mem_cons.mp hm with rfl | hr
            · exact hqn2 (by decide)
            · exact hnot hr) hchk)
        (by decide) (D_sqf_48_nd.filter _) (by simp [h4b]) cert_gen_even2_160M S (hK ▸ hS')
        (fun a ha p hp hbig hpd => by
          have h := hDmem_base 48 hK (Or.inr rfl) a ha p hp (hK ▸ hbig) hpd
          exact List.mem_filter.mpr ⟨(mem_D_sqf_of_div (Or.inr rfl) h.1 h.2.1 h.2.2.1).2 rfl, by simp [h.2.2.2.1]⟩)
        (fun d hd T p hT hdiv => by
          have hd1 : 0 < d := by have := (List.mem_filter.mp (List.mem_filter.mp hd).1).2; simp at this; omega
          simpa using fibre_even_le (by omega) hb_pos hd1 h2b T p
            (fun a ha => (Finset.mem_Icc.mp (hS a (hT a ha).1).1).2)
            (fun a ha => (hT a ha).2.1) (fun a ha => (hT a ha).2.2) hdiv)

structure VerifiedEngine where
  
  pi_32k : ∀ {X : ℕ}, 32768 ≤ X → 60 * (Nat.primesLE X).card ≤ 8 * X + 60 * 428
  pi_32k_mod4 : ∀ {X : ℕ}, 32768 ≤ X → 60 * ((Nat.primesLE X).filter (fun p => p % 4 = 1)).card + 60 * 1338 ≤ 8 * X
  pi_3162 : (Nat.primesLE 3162).card ≤ 446
  pi_4096 : (Nat.primesLE 4096).card ≤ 564
  pi_8192 : (Nat.primesLE 8192).card ≤ 1028
  pi_16384 : (Nat.primesLE 16384).card ≤ 1900
  pi4_4096 : ((Nat.primesLE 4096).filter (fun p => p % 4 = 1)).card ≤ 276
  pi4_8192 : ((Nat.primesLE 8192).filter (fun p => p % 4 = 1)).card ≤ 509
  pi4_16384 : ((Nat.primesLE 16384).filter (fun p => p % 4 = 1)).card ≤ 941
  pi4_32768 : ((Nat.primesLE 32768).filter (fun p => p % 4 = 1)).card ≤ 1746
  pi4_wheel60 : ∀ {X : ℕ}, 32768 ≤ X →
    ((Nat.primesLE X).filter (fun p => 32768 < p ∧ p % 4 = 1)).card ≤ 8 * ((X - 32768) / 60 + 1)
  
  exists_prime_sq_dvd : ∀ {n : ℕ}, ¬ Squarefree n → ∃ p, p.Prime ∧ p * p ∣ n
  not_sq_dvd_of_dvd : ∀ {p a b : ℕ}, p.Prime → p ∣ b → ¬ p * p ∣ a * b + 1
  prime_sq_dvd_mul_add_one_iff : ∀ {p b : ℕ}, p.Prime → ¬ p ∣ b → ∃ c < p * p, ∀ a, p * p ∣ a * b + 1 ↔ a % (p * p) = c
  card_Icc_mod_le : ∀ (N m r : ℕ), ((Finset.Icc 1 N).filter (fun a => a % m = r)).card ≤ N / m + 1
  card_Icc_mod_le_one : ∀ {N m r : ℕ}, N < m → ((Finset.Icc 1 N).filter (fun a => a % m = r)).card ≤ 1
  card_Icc_mod_coprime_le : ∀ {N m₁ m₂ r₁ r₂ : ℕ}, Nat.Coprime m₁ m₂ →
    ((Finset.Icc 1 N).filter (fun a => a % m₁ = r₁ ∧ a % m₂ = r₂)).card ≤ N / (m₁ * m₂) + 1
  c7_lower : ∀ (N : ℕ), (N - 7) / 25 ≤ ((Finset.Icc 1 N).filter (fun a => a % 25 = 7)).card
  crt_237_union_le : ∀ (N r c₂ c₃ c₇ : ℕ), r < 25 → c₂ < 4 → c₃ < 9 → c₇ < 49 →
    ((Finset.Icc 1 N).filter (fun a => a % 25 = r ∧ (a % 4 = c₂ ∨ a % 9 = c₃ ∨ a % 49 = c₇))).card ≤
      612 * (N / 44100 + 1)
  crt_23_union_le : ∀ (N r c₂ c₃ : ℕ), r < 25 → c₂ < 4 → c₃ < 9 →
    ((Finset.Icc 1 N).filter (fun a => a % 25 = r ∧ (a % 4 = c₂ ∨ a % 9 = c₃))).card ≤
      12 * (N / 900 + 1)
  sum_ge11 : ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ 11 ≤ p) → ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 317 / 10000
  sum_no25 : ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 5) → ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 1632 / 10000
  sum_no35 : ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ p ≠ 3 ∧ p ≠ 5) → ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 3021 / 10000
  sum_1m4_ge13 : ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ p % 4 = 1 ∧ 13 ≤ p) → ∑ p ∈ P, (2 : ℝ) / (p : ℝ) ^ 2 ≤ 286 / 10000
  sum_1m4_ge29 : ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ p % 4 = 1 ∧ 29 ≤ p) → ∑ p ∈ P, (2 : ℝ) / (p : ℝ) ^ 2 ≤ 98 / 10000
  sum_1m4_le400 : ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ p % 4 = 1 ∧ 13 ≤ p ∧ p ≤ 400) → ∑ p ∈ P, (2 : ℝ) / (p : ℝ) ^ 2 ≤ 273 / 10000
  sum_1m4_37_400 : ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ p % 4 = 1 ∧ 37 ≤ p ∧ p ≤ 400) → ∑ p ∈ P, (2 : ℝ) / (p : ℝ) ^ 2 ≤ 62 / 10000
  sum_1m4_gt400 : ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ p % 4 = 1 ∧ 401 ≤ p) → ∑ p ∈ P, (2 : ℝ) / (p : ℝ) ^ 2 ≤ 1 / 792
  pi4_400 : ((Nat.primesLE 400).filter (fun p => p % 4 = 1 ∧ 13 ≤ p)).card ≤ 36
  pi4_37_400 : ((Nat.primesLE 400).filter (fun p => p % 4 = 1 ∧ 37 ≤ p)).card ≤ 33
  
  large_mod25_cop : ∀ {N K b : ℕ} (S : Finset ℕ), 5000000 < N → N < 160000000 →
    b ∈ Icc 1 N → ¬ 2 ∣ b → ¬ 3 ∣ b → ¬ 5 ∣ b →
    (∀ a ∈ S, a ∈ Icc 1 N ∧ (a * b + 1) % 25 = 2 ∧
      (∃ p, p.Prime ∧ N < K * p ∧ p * p ∣ a * b + 1) ∧
      (∀ q, q.Prime → K * q ≤ N → ¬ q * q ∣ a * b + 1)) →
    (N ≤ 10000000 → K = 40 → S.card ≤ 6528) ∧
    (N ≤ 40000000 → K = 40 → S.card ≤ 13024) ∧
    (K = 48 → S.card ≤ 37440)
  large_mod25_even : ∀ {N K b : ℕ} (S : Finset ℕ), 5000000 < N → N < 160000000 →
    b ∈ Icc 1 N → 2 ∣ b → ¬ 5 ∣ b →
    (∀ a ∈ S, a ∈ Icc 1 N ∧ (a * b + 1) % 25 = 2 ∧
      (∃ p, p.Prime ∧ N < K * p ∧ p * p ∣ a * b + 1) ∧
      (∀ q, q.Prime → K * q ≤ N → ¬ q * q ∣ a * b + 1)) →
    (N ≤ 10000000 → K = 40 → S.card ≤ 8896) ∧
    (N ≤ 40000000 → K = 40 → S.card ≤ 17792) ∧
    (K = 48 → S.card ≤ 49920)
  large_mod25_div3 : ∀ {N K b : ℕ} (S : Finset ℕ), 5000000 < N → N < 160000000 →
    b ∈ Icc 1 N → ¬ 2 ∣ b → 3 ∣ b → ¬ 5 ∣ b →
    (∀ a ∈ S, a ∈ Icc 1 N ∧ (a * b + 1) % 25 = 2 ∧
      (∃ p, p.Prime ∧ N < K * p ∧ p * p ∣ a * b + 1) ∧
      (∀ q, q.Prime → K * q ≤ N → ¬ q * q ∣ a * b + 1)) →
    (N ≤ 10000000 → K = 40 → S.card ≤ 4928) ∧
    (N ≤ 40000000 → K = 40 → S.card ≤ 10112) ∧
    (K = 48 → S.card ≤ 28288)
  large_any_odd : ∀ {N K b : ℕ} (S : Finset ℕ), 5000000 < N → N < 160000000 →
    b ∈ Icc 1 N → ¬ 2 ∣ b →
    (∀ a ∈ S, a ∈ Icc 1 N ∧
      (∃ p, p.Prime ∧ N < K * p ∧ p * p ∣ a * b + 1) ∧
      (∀ q, q.Prime → K * q ≤ N → ¬ q * q ∣ a * b + 1)) →
    (N ≤ 10000000 → K = 40 → S.card ≤ 8240) ∧
    (N ≤ 40000000 → K = 40 → S.card ≤ 16480) ∧
    (K = 48 → S.card ≤ 46944)
  large_any_even : ∀ {N K b : ℕ} (S : Finset ℕ), 5000000 < N → N < 160000000 →
    b ∈ Icc 1 N → 2 ∣ b →
    (∀ a ∈ S, a ∈ Icc 1 N ∧
      (∃ p, p.Prime ∧ N < K * p ∧ p * p ∣ a * b + 1) ∧
      (∀ q, q.Prime → K * q ≤ N → ¬ q * q ∣ a * b + 1)) →
    (N ≤ 10000000 → K = 40 → S.card ≤ 12416) ∧
    (N ≤ 40000000 → K = 40 → S.card ≤ 24320) ∧
    (K = 48 → S.card ≤ 66496)
  diag_prime_mod4_ge13 : ∀ {a p : ℕ}, (a % 25 ≠ 7 ∧ a % 25 ≠ 18) → p.Prime → p * p ∣ a * a + 1 → p % 4 = 1 ∧ 13 ≤ p
  diag_two_roots : ∀ {p : ℕ}, p.Prime → p ≠ 2 → ∃ r₁ r₂ : ℕ, ∀ a, p * p ∣ a * a + 1 → a % (p * p) = r₁ ∨ a % (p * p) = r₂
  diag_single_root : ∀ {N p : ℕ}, p.Prime → p ≠ 2 → 2 * N < p * p → ((Finset.Icc 1 N).filter (fun a => p * p ∣ a * a + 1)).card ≤ 1
  card_IsStar_mod4_psq_le : ∀ {N p r c : ℕ}, p.Prime → 13 ≤ p → r < 4 → c < p * p →
    (((Finset.Icc 1 N).filter (fun a => (a % 25 ≠ 7 ∧ a % 25 ≠ 18) ∧ a % 4 = r ∧ a % (p * p) = c)).card : ℝ) ≤
      (23 / 100 : ℝ) * (N : ℝ) / (p : ℝ) ^ 2 + 5
  card_IsStar_psq_le : ∀ {N p c : ℕ}, p.Prime → 13 ≤ p → c < p * p →
    (((Finset.Icc 1 N).filter (fun a => (a % 25 ≠ 7 ∧ a % 25 ≠ 18) ∧ a % (p * p) = c)).card : ℝ) ≤
      (23 / 25 : ℝ) * (N : ℝ) / (p : ℝ) ^ 2 + 5
  diag_large_120 : ∀ {N : ℕ} (S : Finset ℕ), 5000000 < N →
    (∀ a ∈ S, a ∈ Icc 1 N ∧ (a % 25 ≠ 7 ∧ a % 25 ≠ 18) ∧
      (∃ p, p.Prime ∧ N < 120 * p ∧ p * p ∣ a * a + 1) ∧
      (∀ q, q.Prime → 120 * q ≤ N → ¬ q * q ∣ a * a + 1)) →
    S.card ≤ 3744

open scoped Classical

end OMA.P_Erdos848_R1_H2_R1_H1
end Middle848

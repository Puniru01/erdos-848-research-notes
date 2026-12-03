import P848DMiddle58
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


end OMA.P_Erdos848_R1_H2_R1_H1

end Middle848

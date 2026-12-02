import BasisBridge848
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Interval
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Count
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.NumberTheory.Primorial
import Mathlib.Order.Interval.Finset.Nat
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

lemma exists_prime_sq_dvd {n : ℕ} (h : ¬ Squarefree n) : ∃ p, p.Prime ∧ p * p ∣ n := by
  rw [Nat.squarefree_iff_prime_squarefree] at h
  push Not at h
  exact h

lemma not_sq_dvd_of_dvd {p a b : ℕ} (hp : p.Prime) (hpb : p ∣ b) : ¬ p * p ∣ a * b + 1 := by
  intro h
  have h1 : p ∣ a * b + 1 := dvd_trans (dvd_mul_left p p) h
  have h2 : p ∣ a * b := dvd_mul_of_dvd_right hpb a
  have h3 : p ∣ 1 := (Nat.dvd_add_right h2).mp h1
  exact hp.one_lt.ne' (Nat.dvd_one.mp h3)

lemma prime_sq_dvd_mul_add_one_iff {p b : ℕ} (hp : p.Prime) (hpb : ¬ p ∣ b) :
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

lemma card_Icc_mod_le (N m r : ℕ) (hm : 0 < m) :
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

lemma card_Icc_mod_le_one {N m r : ℕ} (hNm : N < m) :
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

lemma card_Icc_mod_coprime_le {N m₁ m₂ r₁ r₂ : ℕ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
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

lemma c7_lower (N : ℕ) : (N - 7) / 25 ≤ ((Finset.Icc 1 N).filter (fun a => a % 25 = 7)).card := by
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

lemma card_mod_union_le {N M B : ℕ} (hM : 0 < M) (P : ℕ → Prop) [DecidablePred P]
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

lemma crt_237_union_le (N r c₂ c₃ c₇ : ℕ) (hr : r < 25) (h2 : c₂ < 4) (h3 : c₃ < 9) (h7 : c₇ < 49) :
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

lemma crt_23_union_le (N r c₂ c₃ : ℕ) (hr : r < 25) (h2 : c₂ < 4) (h3 : c₃ < 9) :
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

lemma sum_inv_sq_odd_ge_401 (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ 401 ≤ p) :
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

def primes400 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73,
   79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163,
   167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251,
   257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349,
   353, 359, 367, 373, 379, 383, 389, 397]

lemma prime_le_400_mem {p : ℕ} (hp : p.Prime) (hle : p ≤ 400) : p ∈ primes400 := by
  have hchk : ∀ n : Fin 401, n.val.Prime → n.val ∈ primes400 := by decide +kernel
  exact hchk ⟨p, by omega⟩ hp

lemma sum_inv_sq_list_nat_le {L : List ℕ} {B : ℕ} (hnd : L.Nodup) (hpos : ∀ p ∈ L, 0 < p)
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

lemma sum_inv_sq_ge11_le (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ 11 ≤ p) :
    ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 317 / 10000 := by
  let P1 := P.filter (fun p => p ≤ 400)
  let P2 := P.filter (fun p => ¬ p ≤ 400)
  have hsplit : ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2 =
      (∑ p ∈ P1, (1 : ℝ) / (p : ℝ) ^ 2) + (∑ p ∈ P2, (1 : ℝ) / (p : ℝ) ^ 2) :=
    (Finset.sum_filter_add_sum_filter_not P (fun p => p ≤ 400) _).symm
  have h1 : ∑ p ∈ P1, (1 : ℝ) / (p : ℝ) ^ 2 ≤ (30369976 : ℝ) / 1000000000 := by
    apply sum_inv_sq_list_nat_le (L := primes400.filter (fun p => 11 ≤ p))
    · decide +kernel
    · intro p hp; have := (List.mem_filter.mp hp).2; simp at this; omega
    · decide +kernel
    · intro p hp
      have ⟨hm, hle⟩ := Finset.mem_filter.mp hp
      exact List.mem_filter.mpr ⟨prime_le_400_mem (hP p hm).1 hle, decide_eq_true (hP p hm).2⟩
  have h2 : ∑ p ∈ P2, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 1 / 796 :=
    sum_inv_sq_odd_ge_401 P2 fun p hp => ⟨(hP p (Finset.mem_filter.mp hp).1).1, by have := (Finset.mem_filter.mp hp).2; omega⟩
  rw [hsplit]; linarith

lemma sum_inv_sq_no25_le (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 ∧ p ≠ 5) :
    ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 1632 / 10000 := by
  let P1 := P.filter (fun p => p ≤ 400)
  let P2 := P.filter (fun p => ¬ p ≤ 400)
  have hsplit : ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2 =
      (∑ p ∈ P1, (1 : ℝ) / (p : ℝ) ^ 2) + (∑ p ∈ P2, (1 : ℝ) / (p : ℝ) ^ 2) :=
    (Finset.sum_filter_add_sum_filter_not P (fun p => p ≤ 400) _).symm
  have h1 : ∑ p ∈ P1, (1 : ℝ) / (p : ℝ) ^ 2 ≤ (161889252 : ℝ) / 1000000000 := by
    apply sum_inv_sq_list_nat_le (L := primes400.filter (fun p => p != 2 && p != 5))
    · decide +kernel
    · intro p hp
      have hchk : (primes400.filter (fun x => x != 2 && x != 5)).all (fun x => 0 < x) = true := by decide +kernel
      exact of_decide_eq_true (List.all_eq_true.mp hchk p hp)
    · decide +kernel
    · intro p hp
      have ⟨hm, hle⟩ := Finset.mem_filter.mp hp
      have ⟨hpr, h2, h5⟩ := hP p hm
      refine List.mem_filter.mpr ⟨prime_le_400_mem hpr hle, ?_⟩; simp [h2, h5]
  have h2 : ∑ p ∈ P2, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 1 / 796 :=
    sum_inv_sq_odd_ge_401 P2 fun p hp => ⟨(hP p (Finset.mem_filter.mp hp).1).1, by have := (Finset.mem_filter.mp hp).2; omega⟩
  rw [hsplit]; linarith

lemma sum_inv_sq_no35_le (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 3 ∧ p ≠ 5) :
    ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 3021 / 10000 := by
  let P1 := P.filter (fun p => p ≤ 400)
  let P2 := P.filter (fun p => ¬ p ≤ 400)
  have hsplit : ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2 =
      (∑ p ∈ P1, (1 : ℝ) / (p : ℝ) ^ 2) + (∑ p ∈ P2, (1 : ℝ) / (p : ℝ) ^ 2) :=
    (Finset.sum_filter_add_sum_filter_not P (fun p => p ≤ 400) _).symm
  have h1 : ∑ p ∈ P1, (1 : ℝ) / (p : ℝ) ^ 2 ≤ (300778141 : ℝ) / 1000000000 := by
    apply sum_inv_sq_list_nat_le (L := primes400.filter (fun p => p != 3 && p != 5))
    · decide +kernel
    · intro p hp
      have hchk : (primes400.filter (fun x => x != 3 && x != 5)).all (fun x => 0 < x) = true := by decide +kernel
      exact of_decide_eq_true (List.all_eq_true.mp hchk p hp)
    · decide +kernel
    · intro p hp
      have ⟨hm, hle⟩ := Finset.mem_filter.mp hp
      have ⟨hpr, h3, h5⟩ := hP p hm
      refine List.mem_filter.mpr ⟨prime_le_400_mem hpr hle, ?_⟩; simp [h3, h5]
  have h2 : ∑ p ∈ P2, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 1 / 796 :=
    sum_inv_sq_odd_ge_401 P2 fun p hp => ⟨(hP p (Finset.mem_filter.mp hp).1).1, by have := (Finset.mem_filter.mp hp).2; omega⟩
  rw [hsplit]; linarith

lemma sum_inv_sq_1mod4_tail_ge401 (P2 : Finset ℕ) (hP2 : ∀ p ∈ P2, p % 4 = 1 ∧ 401 ≤ p) :
    ∑ p ∈ P2, (2 : ℝ) / (p : ℝ) ^ 2 ≤ 1 / 792 := by
  let f (m : ℕ) : ℝ := 1 / (8 * ((m : ℝ) - 1)) - 1 / (8 * (m : ℝ))
  have hf_nn : ∀ m : ℕ, 100 ≤ m → 0 ≤ f m := by
    intro m hm
    have hmR : (100 : ℝ) ≤ m := by exact_mod_cast hm
    dsimp [f]
    exact sub_nonneg.mpr (one_div_le_one_div_of_le (by linarith) (by linarith))
  have hM : ∃ M, 100 ≤ M ∧ ∀ p ∈ P2, p / 4 < M := by
    refine ⟨max 100 (P2.sup id / 4 + 1), le_max_left _ _, fun p hp => ?_⟩
    have : p ≤ P2.sup id := Finset.le_sup (f := id) hp
    have : p / 4 ≤ P2.sup id / 4 := Nat.div_le_div_right this
    omega
  obtain ⟨M, hM100, hMP⟩ := hM
  have hinj : Set.InjOn (fun p => p / 4) (P2 : Set ℕ) := by
    intro p hp q hq heq
    dsimp only at heq
    have h4p := (hP2 p hp).1
    have h4q := (hP2 q hq).1
    omega
  have hmaps : Set.MapsTo (fun p => p / 4) (P2 : Set ℕ) ((Finset.Ico 100 M) : Set ℕ) := by
    intro p hp
    have hgt := (hP2 p hp).2
    exact Finset.mem_Ico.mpr ⟨by dsimp only; omega, hMP p hp⟩
  have hterm : ∀ p ∈ P2, (2 : ℝ) / (p : ℝ) ^ 2 ≤ f (p / 4) := by
    intro p hp
    have ⟨h4p, hgt⟩ := hP2 p hp
    have hp_eq : (p : ℝ) = 4 * ((p / 4 : ℕ) : ℝ) + 1 := by exact_mod_cast (show p = 4 * (p / 4) + 1 by omega)
    have hm : (100 : ℝ) ≤ (p / 4 : ℕ) := by exact_mod_cast (show 100 ≤ p / 4 by omega)
    dsimp [f]
    rw [hp_eq]
    have h1 : (0 : ℝ) < (4 * ((p / 4 : ℕ) : ℝ) + 1) ^ 2 := by positivity
    have h2' : (0 : ℝ) < 8 * (((p / 4 : ℕ) : ℝ) - 1) := by linarith
    have h3' : (0 : ℝ) < 8 * ((p / 4 : ℕ) : ℝ) := by linarith
    rw [div_sub_div _ _ h2'.ne' h3'.ne', div_le_div_iff₀ h1 (mul_pos h2' h3')]
    nlinarith
  have htele : ∑ m ∈ Finset.Ico 100 M, f m = 1 / 792 - 1 / (8 * ((M : ℝ) - 1)) := by
    clear hMP hmaps
    induction M, hM100 using Nat.le_induction with
    | base => simp only [Finset.Ico_self, Finset.sum_empty]; norm_num
    | succ k hk ih =>
      rw [Finset.sum_Ico_succ_top hk, ih]
      dsimp [f]; push_cast; ring
  calc ∑ p ∈ P2, (2 : ℝ) / (p : ℝ) ^ 2
      ≤ ∑ p ∈ P2, f (p / 4) := Finset.sum_le_sum hterm
    _ = ∑ m ∈ P2.image (fun p => p / 4), f m := (Finset.sum_image (fun x hx y hy h => hinj hx hy h)).symm
    _ ≤ ∑ m ∈ Finset.Ico 100 M, f m := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro m hm; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hm; exact hmaps hp
        · intro m hm _; exact hf_nn m (Finset.mem_Ico.mp hm).1
    _ = 1 / 792 - 1 / (8 * ((M : ℝ) - 1)) := htele
    _ ≤ 1 / 792 := by
        have hM' : (100 : ℝ) ≤ M := by exact_mod_cast hM100
        have hpos : (0 : ℝ) < 8 * ((M : ℝ) - 1) := by linarith
        have : (0 : ℝ) ≤ 1 / (8 * ((M : ℝ) - 1)) := div_nonneg (by norm_num) hpos.le
        linarith

lemma sum_inv_sq_1mod4_ge13_le (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ p % 4 = 1 ∧ 13 ≤ p) :
    ∑ p ∈ P, (2 : ℝ) / (p : ℝ) ^ 2 ≤ 286 / 10000 := by
  let P1 := P.filter (fun p => p ≤ 400)
  let P2 := P.filter (fun p => ¬ p ≤ 400)
  have hsplit : ∑ p ∈ P, (2 : ℝ) / (p : ℝ) ^ 2 =
      (∑ p ∈ P1, (2 : ℝ) / (p : ℝ) ^ 2) + (∑ p ∈ P2, (2 : ℝ) / (p : ℝ) ^ 2) :=
    (Finset.sum_filter_add_sum_filter_not P (fun p => p ≤ 400) _).symm
  have h1 : ∑ p ∈ P1, (1 : ℝ) / (p : ℝ) ^ 2 ≤ (13639021 : ℝ) / 1000000000 := by
    apply sum_inv_sq_list_nat_le (L := primes400.filter (fun p => p % 4 == 1 && 13 ≤ p))
    · decide +kernel
    · intro p hp
      have hchk : (primes400.filter (fun x => x % 4 == 1 && 13 ≤ x)).all (fun x => 0 < x) = true := by decide +kernel
      exact of_decide_eq_true (List.all_eq_true.mp hchk p hp)
    · decide +kernel
    · intro p hp
      have ⟨hm, hle⟩ := Finset.mem_filter.mp hp
      have ⟨hpr, h4, h13⟩ := hP p hm
      refine List.mem_filter.mpr ⟨prime_le_400_mem hpr hle, ?_⟩; simp [h4, h13]
  have h1' : ∑ p ∈ P1, (2 : ℝ) / (p : ℝ) ^ 2 ≤ 2 * ((13639021 : ℝ) / 1000000000) := by
    have heq : ∑ p ∈ P1, (2 : ℝ) / (p : ℝ) ^ 2 = 2 * ∑ p ∈ P1, (1 : ℝ) / (p : ℝ) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring
    rw [heq]; linarith
  have h2 : ∑ p ∈ P2, (2 : ℝ) / (p : ℝ) ^ 2 ≤ 1 / 792 :=
    sum_inv_sq_1mod4_tail_ge401 P2 fun p hp =>
      ⟨(hP p (Finset.mem_filter.mp hp).1).2.1, by have := (Finset.mem_filter.mp hp).2; omega⟩
  rw [hsplit]; linarith

lemma sum_inv_sq_1mod4_ge29_le (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ p % 4 = 1 ∧ 29 ≤ p) :
    ∑ p ∈ P, (2 : ℝ) / (p : ℝ) ^ 2 ≤ 98 / 10000 := by
  let P1 := P.filter (fun p => p ≤ 400)
  let P2 := P.filter (fun p => ¬ p ≤ 400)
  have hsplit : ∑ p ∈ P, (2 : ℝ) / (p : ℝ) ^ 2 =
      (∑ p ∈ P1, (2 : ℝ) / (p : ℝ) ^ 2) + (∑ p ∈ P2, (2 : ℝ) / (p : ℝ) ^ 2) :=
    (Finset.sum_filter_add_sum_filter_not P (fun p => p ≤ 400) _).symm
  have h1 : ∑ p ∈ P1, (1 : ℝ) / (p : ℝ) ^ 2 ≤ (4261653 : ℝ) / 1000000000 := by
    apply sum_inv_sq_list_nat_le (L := primes400.filter (fun p => p % 4 == 1 && 29 ≤ p))
    · decide +kernel
    · intro p hp
      have hchk : (primes400.filter (fun x => x % 4 == 1 && 29 ≤ x)).all (fun x => 0 < x) = true := by decide +kernel
      exact of_decide_eq_true (List.all_eq_true.mp hchk p hp)
    · decide +kernel
    · intro p hp
      have ⟨hm, hle⟩ := Finset.mem_filter.mp hp
      have ⟨hpr, h4, h29⟩ := hP p hm
      refine List.mem_filter.mpr ⟨prime_le_400_mem hpr hle, ?_⟩; simp [h4, h29]
  have h1' : ∑ p ∈ P1, (2 : ℝ) / (p : ℝ) ^ 2 ≤ 2 * ((4261653 : ℝ) / 1000000000) := by
    have heq : ∑ p ∈ P1, (2 : ℝ) / (p : ℝ) ^ 2 = 2 * ∑ p ∈ P1, (1 : ℝ) / (p : ℝ) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring
    rw [heq]; linarith
  have h2 : ∑ p ∈ P2, (2 : ℝ) / (p : ℝ) ^ 2 ≤ 1 / 792 :=
    sum_inv_sq_1mod4_tail_ge401 P2 fun p hp =>
      ⟨(hP p (Finset.mem_filter.mp hp).1).2.1, by have := (Finset.mem_filter.mp hp).2; omega⟩
  rw [hsplit]; linarith

theorem coprime_factor_ext {a c a' c' : ℕ}
    (pos : 0 < a * c) (eq : a * c = a' * c') (ha : a.Coprime c) (ha' : a'.Coprime c')
    (hs : a.primeFactors = a'.primeFactors) : a = a' := by
  have pos' : 0 < a' * c' := eq ▸ pos
  have ac := Nat.pos_of_mul_pos_right pos
  have av := Nat.pos_of_mul_pos_left pos
  have ac' := Nat.pos_of_mul_pos_right pos'
  have av' := Nat.pos_of_mul_pos_left pos'
  have h : a.Coprime c' := (Nat.disjoint_primeFactors (by positivity) (by positivity)).mp
    (hs ▸ ha'.disjoint_primeFactors)
  have h' : a'.Coprime c := (Nat.disjoint_primeFactors (by positivity) (by positivity)).mp
    (hs ▸ ha.disjoint_primeFactors)
  apply Nat.dvd_antisymm
  · exact h.dvd_of_dvd_mul_right (eq ▸ dvd_mul_right a c)
  · exact h'.dvd_of_dvd_mul_right (eq ▸ dvd_mul_right a' c')

theorem count_unitary_keys (b : ℕ) (bpos : 0 < b) :
    (b.divisors.filter (fun g => (Nat.gcd g (b / g)) ∣ 2)).card ≤ 2 * 2 ^ b.primeFactors.card := by
  classical
  let k (g : ℕ) := Nat.gcd g (b / g)
  let a (g : ℕ) := g / k g
  let c (g : ℕ) := (b / g) / k g
  let D := b.divisors.filter (fun g => k g ∣ 2)
  let K := (Finset.Icc 1 2) ×ˢ b.primeFactors.powerset
  let code (g : ℕ) := (k g, (a g).primeFactors)
  have gd {g : ℕ} (hg : g ∈ D) : g ∣ b := (Nat.mem_divisors.mp (Finset.mem_filter.mp hg).1).1
  have kg {g : ℕ} (hg : g ∈ D) : 0 < k g := Nat.gcd_pos_of_pos_left _ (Nat.pos_of_dvd_of_pos (gd hg) bpos)
  have ag (g : ℕ) : a g * k g = g := Nat.div_mul_cancel (Nat.gcd_dvd_left ..)
  have cg (g : ℕ) : c g * k g = b / g := Nat.div_mul_cancel (Nat.gcd_dvd_right ..)
  have B {g : ℕ} (hg : g ∈ D) : (a g * c g) * (k g * k g) = b := calc
    _ = (a g * k g) * (c g * k g) := by ring
    _ = b := by rw [ag, cg, Nat.mul_div_cancel' (gd hg)]
  have count : D.card ≤ K.card := by
    apply Finset.card_le_card_of_injOn code
    · intro g hg
      refine Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨kg hg, ?_⟩, Finset.mem_powerset.mpr ?_⟩
      · exact Nat.le_of_dvd (by decide) (Finset.mem_filter.mp hg).2
      · exact Nat.primeFactors_mono ((Nat.div_dvd_of_dvd (Nat.gcd_dvd_left ..)).trans (gd hg)) bpos.ne'
    · intro x hx y hy he
      have hk : k x = k y := congrArg Prod.fst he
      have hs : (a x).primeFactors = (a y).primeFactors := congrArg Prod.snd he
      have e : a x * c x = a y * c y := by
        apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (kg hx) (kg hx))
        rw [B hx, hk, B hy]
      have pp : 0 < a x * c x := Nat.pos_of_mul_pos_right (show 0 < (a x * c x) * (k x * k x) by rw [B hx]; exact bpos)
      have ax := coprime_factor_ext pp e (Nat.coprime_div_gcd_div_gcd (kg hx)) (Nat.coprime_div_gcd_div_gcd (kg hy)) hs
      rw [← ag x, ← ag y, ax, hk]
  simpa [K, Finset.card_product] using count

theorem count_unitary_keys_not_four_dvd {b : ℕ} (bpos : 0 < b) (h4 : ¬ 4 ∣ b) :
    (b.divisors.filter (fun g => (Nat.gcd g (b / g)) ∣ 2)).card ≤ 2 ^ b.primeFactors.card := by
  classical
  let D := b.divisors.filter (fun g => (Nat.gcd g (b / g)) ∣ 2)
  have hcop : ∀ g ∈ D, g.Coprime (b / g) := by
    intro g hg
    have hd : g ∣ b := (Nat.mem_divisors.mp (Finset.mem_filter.mp hg).1).1
    have hk2 : Nat.gcd g (b / g) ∣ 2 := (Finset.mem_filter.mp hg).2
    have hkpos : 0 < Nat.gcd g (b / g) := Nat.gcd_pos_of_pos_left _ (Nat.pos_of_dvd_of_pos hd bpos)
    have hkle : Nat.gcd g (b / g) ≤ 2 := Nat.le_of_dvd (by decide) hk2
    have hne2 : Nat.gcd g (b / g) ≠ 2 := by
      intro h2
      have h2g : 2 ∣ g := h2 ▸ Nat.gcd_dvd_left g (b / g)
      have h2bg : 2 ∣ b / g := h2 ▸ Nat.gcd_dvd_right g (b / g)
      have h4b : 4 ∣ g * (b / g) := Nat.mul_dvd_mul h2g h2bg
      rw [Nat.mul_div_cancel' hd] at h4b
      exact h4 h4b
    exact show Nat.gcd g (b / g) = 1 by omega
  have count : D.card ≤ b.primeFactors.powerset.card := by
    apply Finset.card_le_card_of_injOn Nat.primeFactors
    · intro g hg
      exact Finset.mem_powerset.mpr (Nat.primeFactors_mono (Nat.mem_divisors.mp (Finset.mem_filter.mp hg).1).1 bpos.ne')
    · intro x hx y hy hs
      have hdx : x ∣ b := (Nat.mem_divisors.mp (Finset.mem_filter.mp hx).1).1
      have hdy : y ∣ b := (Nat.mem_divisors.mp (Finset.mem_filter.mp hy).1).1
      have heq : x * (b / x) = y * (b / y) := by rw [Nat.mul_div_cancel' hdx, Nat.mul_div_cancel' hdy]
      have hpos : 0 < x * (b / x) := by rw [Nat.mul_div_cancel' hdx]; exact bpos
      exact coprime_factor_ext hpos heq (hcop x hx) (hcop y hy) hs
  simpa using count

theorem root_factor {B D R X T U : ℤ}
    (hr : D * R ^ 2 = B * T + 1) (hx : D * X ^ 2 = B * U + 1) : B ∣ (X - R) * (X + R) := by
  refine ⟨R ^ 2 * U - X ^ 2 * T, ?_⟩
  linear_combination R ^ 2 * hx - X ^ 2 * hr

theorem gcd_times_sum {B R X : ℤ} (hx : B ∣ (X - R) * (X + R)) :
    B ∣ (Int.gcd B (X - R) : ℤ) * (X + R) := by
  obtain ⟨q, hq⟩ := hx
  refine ⟨Int.gcdA B (X - R) * (X + R) + Int.gcdB B (X - R) * q, ?_⟩
  rw [Int.gcd_eq_gcd_ab]
  linear_combination Int.gcdB B (X - R) * hq

theorem roots_in_class {B D R X Y T U V : ℤ}
    (hr : D * R ^ 2 = B * T + 1) (hx : D * X ^ 2 = B * U + 1) (hy : D * Y ^ 2 = B * V + 1)
    (hg : Int.gcd B (X - R) = Int.gcd B (Y - R)) : B ∣ 2 * (Y - X) := by
  let g : ℤ := Int.gcd B (X - R)
  have h1 : B ∣ g * (X + R) := gcd_times_sum (root_factor hr hx)
  have h2 : B ∣ g * (Y + R) := by
    have hge : g = (Int.gcd B (Y - R) : ℤ) := by dsimp [g]; exact_mod_cast hg
    rw [hge]; exact gcd_times_sum (root_factor hr hy)
  have h3 : B ∣ g * (Y - X) := by
    have := dvd_sub h2 h1
    rwa [show g * (Y + R) - g * (X + R) = g * (Y - X) by ring] at this
  have h4 : B ∣ (Y - R) * (Y - X) := by
    obtain ⟨q, hq⟩ := h3
    have hge : g = (Int.gcd B (Y - R) : ℤ) := by dsimp [g]; exact_mod_cast hg
    have hdiv : g ∣ Y - R := by rw [hge]; exact Int.gcd_dvd_right ..
    obtain ⟨k, hk⟩ := hdiv
    refine ⟨k * q, ?_⟩
    linear_combination (Y - X) * hk + k * hq
  have h5 : B ∣ (X - R) * (Y - X) := by
    obtain ⟨q, hq⟩ := h3
    obtain ⟨k, hk⟩ := Int.gcd_dvd_right B (X - R)
    refine ⟨k * q, ?_⟩
    linear_combination (Y - X) * hk + k * hq
  have h6 : B ∣ (Y - X) ^ 2 := by
    have := dvd_sub h4 h5
    rwa [show (Y - R) * (Y - X) - (X - R) * (Y - X) = (Y - X) ^ 2 by ring] at this
  have h7 : B ∣ (Y - X) * (Y + X) := root_factor hx hy
  have h8 : B ∣ 2 * Y * (Y - X) := by
    have := dvd_add h6 h7
    rwa [show (Y - X) ^ 2 + (Y - X) * (Y + X) = 2 * Y * (Y - X) by ring] at this
  have h9 : B ∣ 2 * (D * Y ^ 2) * (Y - X) := by
    obtain ⟨q, hq⟩ := h8
    exact ⟨D * Y * q, by linear_combination D * Y * hq⟩
  rw [hy] at h9
  have h10 : B ∣ 2 * (B * V) * (Y - X) := ⟨2 * V * (Y - X), by ring⟩
  have h11 := dvd_sub h9 h10
  rwa [show 2 * (B * V + 1) * (Y - X) - 2 * (B * V) * (Y - X) = 2 * (Y - X) by ring] at h11

theorem root_key_valid {b d r x t u : ℕ} (bp : 0 < b)
    (hr : (d : ℤ) * (r : ℤ) ^ 2 = (b : ℤ) * (t : ℤ) + 1)
    (hx : (d : ℤ) * (x : ℤ) ^ 2 = (b : ℤ) * (u : ℤ) + 1) :
    Nat.gcd (Int.gcd (b : ℤ) ((x : ℤ) - (r : ℤ))) (b / Int.gcd (b : ℤ) ((x : ℤ) - (r : ℤ))) ∣ 2 := by
  let g := Int.gcd (b : ℤ) ((x : ℤ) - (r : ℤ))
  have hg_dvd : g ∣ b := by
    have : (g : ℤ) ∣ (b : ℤ) := Int.gcd_dvd_left ..
    exact_mod_cast this
  have hg_pos : 0 < g := Nat.pos_of_dvd_of_pos hg_dvd bp
  let h := b / g
  have hgh : g * h = b := Nat.mul_div_cancel' hg_dvd
  have h1 : (b : ℤ) ∣ (g : ℤ) * ((x : ℤ) + (r : ℤ)) := gcd_times_sum (root_factor hr hx)
  have h2 : (h : ℤ) ∣ (x : ℤ) + (r : ℤ) := by
    obtain ⟨q, hq⟩ := h1
    refine ⟨q, ?_⟩
    have hb : (b : ℤ) = (g : ℤ) * (h : ℤ) := by exact_mod_cast hgh.symm
    have hg0 : (g : ℤ) ≠ 0 := by exact_mod_cast hg_pos.ne'
    apply mul_left_cancel₀ hg0
    linear_combination hq + q * hb
  have h3 : (g : ℤ) ∣ (x : ℤ) - (r : ℤ) := Int.gcd_dvd_right ..
  let k := Nat.gcd g h
  have hkg : (k : ℤ) ∣ (g : ℤ) := by exact_mod_cast Nat.gcd_dvd_left g h
  have hkh : (k : ℤ) ∣ (h : ℤ) := by exact_mod_cast Nat.gcd_dvd_right g h
  have hkx_sub : (k : ℤ) ∣ (x : ℤ) - (r : ℤ) := hkg.trans h3
  have hkx_add : (k : ℤ) ∣ (x : ℤ) + (r : ℤ) := hkh.trans h2
  have hk2x : (k : ℤ) ∣ 2 * (x : ℤ) := by
    have := dvd_add hkx_add hkx_sub
    rwa [show ((x : ℤ) + (r : ℤ)) + ((x : ℤ) - (r : ℤ)) = 2 * (x : ℤ) by ring] at this
  have hk2dx2 : (k : ℤ) ∣ 2 * ((d : ℤ) * (x : ℤ) ^ 2) := by
    obtain ⟨q, hq⟩ := hk2x
    exact ⟨(d : ℤ) * (x : ℤ) * q, by linear_combination (d : ℤ) * (x : ℤ) * hq⟩
  rw [hx] at hk2dx2
  have hkb : (k : ℤ) ∣ (b : ℤ) := hkg.trans (by exact_mod_cast hg_dvd)
  have hk2bu : (k : ℤ) ∣ 2 * ((b : ℤ) * (u : ℤ)) := by
    obtain ⟨q, hq⟩ := hkb
    exact ⟨2 * (u : ℤ) * q, by linear_combination 2 * (u : ℤ) * hq⟩
  have hk2 : (k : ℤ) ∣ 2 := by
    have := dvd_sub hk2dx2 hk2bu
    rwa [show 2 * ((b : ℤ) * (u : ℤ) + 1) - 2 * ((b : ℤ) * (u : ℤ)) = 2 by ring] at this
  change k ∣ 2
  exact_mod_cast hk2

end OMA.P_Erdos848_R1_H2_R1_H1
end Middle848

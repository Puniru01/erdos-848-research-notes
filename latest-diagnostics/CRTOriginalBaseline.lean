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


end OMA.P_Erdos848_R1_H2_R1_H1
end Middle848

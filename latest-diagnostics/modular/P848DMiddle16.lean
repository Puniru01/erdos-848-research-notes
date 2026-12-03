import P848DMiddle15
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


end OMA.P_Erdos848_R1_H2_R1_H1

end Middle848

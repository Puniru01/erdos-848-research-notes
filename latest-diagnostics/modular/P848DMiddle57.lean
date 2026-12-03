import P848DMiddle56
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
lemma card_Icc_mod_ge {N m r : ℕ} (hm : 0 < m) (hr : r < m) :
    N / m ≤ ((Finset.Icc 1 N).filter (fun a => a % m = r)).card + 1 := by
  let f (k : ℕ) : ℕ := k * m + r
  have hinj : Set.InjOn f ((Finset.Ico 1 (N / m)) : Set ℕ) := by
    intro x _ y _ h; dsimp [f] at h; nlinarith
  have hmaps : Set.MapsTo f ((Finset.Ico 1 (N / m)) : Set ℕ)
      (((Finset.Icc 1 N).filter (fun a => a % m = r)) : Set ℕ) := by
    intro k hk
    have ⟨hk1, hkl⟩ := Finset.mem_Ico.mp hk
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by dsimp [f]; nlinarith, ?_⟩, ?_⟩
    · dsimp [f]
      have h1 : (k + 1) * m ≤ (N / m) * m := Nat.mul_le_mul_right m hkl
      have h2 : (N / m) * m ≤ N := Nat.div_mul_le_self N m
      nlinarith
    · dsimp [f]; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr]
  have hc := Finset.card_le_card_of_injOn f hmaps hinj
  simp only [Nat.card_Ico] at hc
  omega

lemma card_Icc_mod_coprime_ge {N m₁ m₂ r₁ r₂ : ℕ} (hcop : Nat.Coprime m₁ m₂)
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hr₁ : r₁ < m₁) (hr₂ : r₂ < m₂) :
    N / (m₁ * m₂) ≤ ((Finset.Icc 1 N).filter (fun a => a % m₁ = r₁ ∧ a % m₂ = r₂)).card + 1 := by
  let x := Nat.chineseRemainder hcop r₁ r₂
  let r := x.val % (m₁ * m₂)
  have hm : 0 < m₁ * m₂ := Nat.mul_pos hm₁ hm₂
  have hr : r < m₁ * m₂ := Nat.mod_lt _ hm
  have hsub : (Finset.Icc 1 N).filter (fun a => a % (m₁ * m₂) = r) ⊆
      (Finset.Icc 1 N).filter (fun a => a % m₁ = r₁ ∧ a % m₂ = r₂) := by
    intro a ha
    have ⟨haI, har⟩ := Finset.mem_filter.mp ha
    have hmod : a ≡ x.val [MOD m₁ * m₂] := by change a % (m₁ * m₂) = x.val % (m₁ * m₂); exact har
    have ⟨h1, h2⟩ := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mpr hmod
    have h1' : a % m₁ = r₁ := by
      have := h1.trans x.property.1; change a % m₁ = r₁ % m₁ at this; rwa [Nat.mod_eq_of_lt hr₁] at this
    have h2' : a % m₂ = r₂ := by
      have := h2.trans x.property.2; change a % m₂ = r₂ % m₂ at this; rwa [Nat.mod_eq_of_lt hr₂] at this
    exact Finset.mem_filter.mpr ⟨haI, h1', h2'⟩
  have h1 := card_Icc_mod_ge (N := N) hm hr
  have h2 := Finset.card_le_card hsub
  omega

lemma nat_div_le_real_0 (a b : ℕ) (hb : 0 < b) : ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  rw [le_div_iff₀ (by exact_mod_cast hb)]
  exact_mod_cast Nat.div_mul_le_self a b

lemma nat_div_ge_real_0 (a b : ℕ) (hb : 0 < b) : (a : ℝ) / (b : ℝ) - 1 ≤ ((a / b : ℕ) : ℝ) := by
  have h1 : a < (a / b) * b + b := Nat.lt_div_mul_add hb
  have h2 : (a : ℝ) < ((a / b : ℕ) : ℝ) * (b : ℝ) + (b : ℝ) := by exact_mod_cast h1
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [sub_le_iff_le_add, div_le_iff₀ hbR]; nlinarith

lemma card_IsStar_psq_le_impl {N p c : ℕ} (hp : p.Prime) (hp13 : 13 ≤ p) (hc : c < p * p) :
    (((Finset.Icc 1 N).filter (fun a => (a % 25 ≠ 7 ∧ a % 25 ≠ 18) ∧ a % (p * p) = c)).card : ℝ) ≤
      (23 / 25 : ℝ) * (N : ℝ) / (p : ℝ) ^ 2 + 5 := by
  let A := (Finset.Icc 1 N).filter (fun a => a % (p * p) = c)
  let B7 := A.filter (fun a => a % 25 = 7)
  let B18 := A.filter (fun a => a % 25 = 18)
  let S := (Finset.Icc 1 N).filter (fun a => (a % 25 ≠ 7 ∧ a % 25 ≠ 18) ∧ a % (p * p) = c)
  have hdisj1 : Disjoint B7 B18 := Finset.disjoint_left.mpr fun a h1 h2 => by
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hdisj2 : Disjoint S (B7 ∪ B18) := Finset.disjoint_left.mpr fun a h1 h2 => by
    have hst := (Finset.mem_filter.mp h1).2.1
    rcases Finset.mem_union.mp h2 with h7 | h18
    · exact hst.1 (Finset.mem_filter.mp h7).2
    · exact hst.2 (Finset.mem_filter.mp h18).2
  have hsub : S ∪ (B7 ∪ B18) ⊆ A := fun a ha => by
    rcases Finset.mem_union.mp ha with hs | hu
    · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hs).1, (Finset.mem_filter.mp hs).2.2⟩
    · rcases Finset.mem_union.mp hu with h7 | h18
      · exact (Finset.mem_filter.mp h7).1
      · exact (Finset.mem_filter.mp h18).1
  have hcard : S.card + B7.card + B18.card ≤ A.card := by
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1] at h1; omega
  have hA : A.card ≤ N / (p * p) + 1 := card_Icc_mod_le N (p * p) c (Nat.mul_pos hp.pos hp.pos)
  have hcop : Nat.Coprime 25 (p * p) := by
    rw [show (25 : ℕ) = 5 ^ 2 by decide, ← pow_two]
    exact ((Nat.prime_five.coprime_iff_not_dvd.mpr (fun h => by
      rcases hp.eq_one_or_self_of_dvd 5 h with h1 | h5 <;> omega)).pow_left 2).pow_right 2
  have hB7_eq : B7 = (Finset.Icc 1 N).filter (fun a => a % 25 = 7 ∧ a % (p * p) = c) := by
    ext a; simp only [B7, A, Finset.mem_filter]; tauto
  have hB18_eq : B18 = (Finset.Icc 1 N).filter (fun a => a % 25 = 18 ∧ a % (p * p) = c) := by
    ext a; simp only [B18, A, Finset.mem_filter]; tauto
  have hpp : 0 < p * p := Nat.mul_pos hp.pos hp.pos
  have hB7 := hB7_eq ▸ card_Icc_mod_coprime_ge (N := N) hcop (by decide) hpp (by decide : 7 < 25) hc
  have hB18 := hB18_eq ▸ card_Icc_mod_coprime_ge (N := N) hcop (by decide) hpp (by decide : 18 < 25) hc
  have hcardR : (S.card : ℝ) + (B7.card : ℝ) + (B18.card : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hcard
  have hAR : (A.card : ℝ) ≤ ((N / (p * p) : ℕ) : ℝ) + 1 := by exact_mod_cast hA
  have hB7R : ((N / (25 * (p * p)) : ℕ) : ℝ) ≤ (B7.card : ℝ) + 1 := by exact_mod_cast hB7
  have hB18R : ((N / (25 * (p * p)) : ℕ) : ℝ) ≤ (B18.card : ℝ) + 1 := by exact_mod_cast hB18
  have hdivA := nat_div_le_real_0 N (p * p) hpp
  have hdivB := nat_div_ge_real_0 N (25 * (p * p)) (Nat.mul_pos (by decide) hpp)
  have heqA : (N : ℝ) / ((p * p : ℕ) : ℝ) = (N : ℝ) / (p : ℝ) ^ 2 := by push_cast; ring
  have heqB : (N : ℝ) / ((25 * (p * p) : ℕ) : ℝ) = (1 / 25 : ℝ) * (N : ℝ) / (p : ℝ) ^ 2 := by push_cast; ring
  linarith [show (23 / 25 : ℝ) * (N : ℝ) / (p : ℝ) ^ 2 = (N : ℝ) / (p : ℝ) ^ 2 - 2 * ((1 / 25 : ℝ) * (N : ℝ) / (p : ℝ) ^ 2) by ring]

lemma card_IsStar_mod4_psq_le_impl {N p r c : ℕ} (hp : p.Prime) (hp13 : 13 ≤ p) (hr : r < 4) (hc : c < p * p) :
    (((Finset.Icc 1 N).filter (fun a => (a % 25 ≠ 7 ∧ a % 25 ≠ 18) ∧ a % 4 = r ∧ a % (p * p) = c)).card : ℝ) ≤
      (23 / 100 : ℝ) * (N : ℝ) / (p : ℝ) ^ 2 + 5 := by
  let A := (Finset.Icc 1 N).filter (fun a => a % 4 = r ∧ a % (p * p) = c)
  let B7 := A.filter (fun a => a % 25 = 7)
  let B18 := A.filter (fun a => a % 25 = 18)
  let S := (Finset.Icc 1 N).filter (fun a => (a % 25 ≠ 7 ∧ a % 25 ≠ 18) ∧ a % 4 = r ∧ a % (p * p) = c)
  have hdisj1 : Disjoint B7 B18 := Finset.disjoint_left.mpr fun a h1 h2 => by
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hdisj2 : Disjoint S (B7 ∪ B18) := Finset.disjoint_left.mpr fun a h1 h2 => by
    have hst := (Finset.mem_filter.mp h1).2.1
    rcases Finset.mem_union.mp h2 with h7 | h18
    · exact hst.1 (Finset.mem_filter.mp h7).2
    · exact hst.2 (Finset.mem_filter.mp h18).2
  have hsub : S ∪ (B7 ∪ B18) ⊆ A := fun a ha => by
    rcases Finset.mem_union.mp ha with hs | hu
    · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hs).1, (Finset.mem_filter.mp hs).2.2⟩
    · rcases Finset.mem_union.mp hu with h7 | h18
      · exact (Finset.mem_filter.mp h7).1
      · exact (Finset.mem_filter.mp h18).1
  have hcard : S.card + B7.card + B18.card ≤ A.card := by
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1] at h1; omega
  have hcop4 : Nat.Coprime 4 (p * p) := by
    rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_two]
    exact ((Nat.prime_two.coprime_iff_not_dvd.mpr (fun h => by
      rcases hp.eq_one_or_self_of_dvd 2 h with h1 | h2 <;> omega)).pow_left 2).pow_right 2
  have hcop25 : Nat.Coprime 25 (p * p) := by
    rw [show (25 : ℕ) = 5 ^ 2 by decide, ← pow_two]
    exact ((Nat.prime_five.coprime_iff_not_dvd.mpr (fun h => by
      rcases hp.eq_one_or_self_of_dvd 5 h with h1 | h5 <;> omega)).pow_left 2).pow_right 2
  have hcop100 : Nat.Coprime 100 (p * p) := (show (100 : ℕ) = 25 * 4 by decide) ▸ hcop25.mul_left hcop4
  have hA : A.card ≤ N / (4 * (p * p)) + 1 := card_Icc_mod_coprime_le (by decide) (Nat.mul_pos hp.pos hp.pos) hcop4
  let r7 := (Nat.chineseRemainder (by decide : Nat.Coprime 25 4) 7 r).val % 100
  let r18 := (Nat.chineseRemainder (by decide : Nat.Coprime 25 4) 18 r).val % 100
  have hB_ge : ∀ r25 < 25,
      N / (100 * (p * p)) ≤ (A.filter (fun a => a % 25 = r25)).card + 1 := by
    intro r25 hr25
    let x := Nat.chineseRemainder (by decide : Nat.Coprime 25 4) r25 r
    have hsubB : (Finset.Icc 1 N).filter (fun a => a % 100 = x.val % 100 ∧ a % (p * p) = c) ⊆
        A.filter (fun a => a % 25 = r25) := fun a ha => by
      have ⟨haI, h100, hpc⟩ := Finset.mem_filter.mp ha
      have hmod : a ≡ x.val [MOD 25 * 4] := h100
      have ⟨h25, h4⟩ := (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 25 4)).mpr hmod
      have ha25 : a % 25 = r25 := by
        have := h25.trans x.property.1; change a % 25 = r25 % 25 at this; rwa [Nat.mod_eq_of_lt hr25] at this
      have ha4 : a % 4 = r := by
        have := h4.trans x.property.2; change a % 4 = r % 4 at this; rwa [Nat.mod_eq_of_lt hr] at this
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨haI, ha4, hpc⟩, ha25⟩
    have hpp : 0 < p * p := Nat.mul_pos hp.pos hp.pos
    have h1 := card_Icc_mod_coprime_ge (N := N) hcop100 (by decide) hpp (Nat.mod_lt x.val (by decide)) hc
    have h2 := Finset.card_le_card hsubB
    omega
  have hpp : 0 < p * p := Nat.mul_pos hp.pos hp.pos
  have hB7 := hB_ge 7 (by decide)
  have hB18 := hB_ge 18 (by decide)
  have hcardR : (S.card : ℝ) + (B7.card : ℝ) + (B18.card : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hcard
  have hAR : (A.card : ℝ) ≤ ((N / (4 * (p * p)) : ℕ) : ℝ) + 1 := by exact_mod_cast hA
  have hB7R : ((N / (100 * (p * p)) : ℕ) : ℝ) ≤ (B7.card : ℝ) + 1 := by exact_mod_cast hB7
  have hB18R : ((N / (100 * (p * p)) : ℕ) : ℝ) ≤ (B18.card : ℝ) + 1 := by exact_mod_cast hB18
  have hdivA := nat_div_le_real_0 N (4 * (p * p)) (Nat.mul_pos (by decide) hpp)
  have hdivB := nat_div_ge_real_0 N (100 * (p * p)) (Nat.mul_pos (by decide) hpp)
  have heqA : (N : ℝ) / ((4 * (p * p) : ℕ) : ℝ) = (1 / 4 : ℝ) * (N : ℝ) / (p : ℝ) ^ 2 := by push_cast; ring
  have heqB : (N : ℝ) / ((100 * (p * p) : ℕ) : ℝ) = (1 / 100 : ℝ) * (N : ℝ) / (p : ℝ) ^ 2 := by push_cast; ring
  linarith [show (23 / 100 : ℝ) * (N : ℝ) / (p : ℝ) ^ 2 = (1 / 4 : ℝ) * (N : ℝ) / (p : ℝ) ^ 2 - 2 * ((1 / 100 : ℝ) * (N : ℝ) / (p : ℝ) ^ 2) by ring]

lemma prime_chain_53 :
    ([53, 59, 61, 67] : List ℕ).IsChain (fun x y => ∀ q : ℕ, q.Prime → x < q → y ≤ q) := by
  have h1 : ∀ q : ℕ, q.Prime → 53 < q → 59 ≤ q := fun q hq hgt => by
    by_contra hlt; push Not at hlt; have : q ≤ 58 := by omega
    interval_cases q <;> exact absurd hq (by decide)
  have h2 : ∀ q : ℕ, q.Prime → 59 < q → 61 ≤ q := fun q hq hgt => by
    by_contra hlt; push Not at hlt; have : q ≤ 60 := by omega
    interval_cases q <;> exact absurd hq (by decide)
  have h3 : ∀ q : ℕ, q.Prime → 61 < q → 67 ≤ q := fun q hq hgt => by
    by_contra hlt; push Not at hlt; have : q ≤ 66 := by omega
    interval_cases q <;> exact absurd hq (by decide)
  simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
  exact ⟨h1, h2, h3⟩

lemma prime_chain_37 :
    ([37, 41, 43, 47, 53] : List ℕ).IsChain (fun x y => ∀ q : ℕ, q.Prime → x < q → y ≤ q) := by
  have h1 : ∀ q : ℕ, q.Prime → 37 < q → 41 ≤ q := fun q hq hgt => by
    by_contra hlt; push Not at hlt; have : q ≤ 40 := by omega
    interval_cases q <;> exact absurd hq (by decide)
  have h2 : ∀ q : ℕ, q.Prime → 41 < q → 43 ≤ q := fun q hq hgt => by
    by_contra hlt; push Not at hlt; have : q ≤ 42 := by omega
    interval_cases q <;> exact absurd hq (by decide)
  have h3 : ∀ q : ℕ, q.Prime → 43 < q → 47 ≤ q := fun q hq hgt => by
    by_contra hlt; push Not at hlt; have : q ≤ 46 := by omega
    interval_cases q <;> exact absurd hq (by decide)
  have h4 : ∀ q : ℕ, q.Prime → 47 < q → 53 ≤ q := fun q hq hgt => by
    by_contra hlt; push Not at hlt; have : q ≤ 52 := by omega
    interval_cases q <;> exact absurd hq (by decide)
  simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
  exact ⟨h1, h2, h3, h4⟩

lemma prime_chain_29 :
    ([29, 31, 37, 41, 43, 47] : List ℕ).IsChain (fun x y => ∀ q : ℕ, q.Prime → x < q → y ≤ q) := by
  have h1 : ∀ q : ℕ, q.Prime → 29 < q → 31 ≤ q := fun q hq hgt => by
    by_contra hlt; push Not at hlt; have : q ≤ 30 := by omega
    interval_cases q <;> exact absurd hq (by decide)
  have h2 : ∀ q : ℕ, q.Prime → 31 < q → 37 ≤ q := fun q hq hgt => by
    by_contra hlt; push Not at hlt; have : q ≤ 36 := by omega
    interval_cases q <;> exact absurd hq (by decide)
  have h3 : ∀ q : ℕ, q.Prime → 37 < q → 41 ≤ q := fun q hq hgt => by
    by_contra hlt; push Not at hlt; have : q ≤ 40 := by omega
    interval_cases q <;> exact absurd hq (by decide)
  have h4 : ∀ q : ℕ, q.Prime → 41 < q → 43 ≤ q := fun q hq hgt => by
    by_contra hlt; push Not at hlt; have : q ≤ 42 := by omega
    interval_cases q <;> exact absurd hq (by decide)
  have h5 : ∀ q : ℕ, q.Prime → 43 < q → 47 ≤ q := fun q hq hgt => by
    by_contra hlt; push Not at hlt; have : q ≤ 46 := by omega
    interval_cases q <;> exact absurd hq (by decide)
  simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
  exact ⟨h1, h2, h3, h4, h5⟩

open scoped Classical


end OMA.P_Erdos848_R1_H2_R1_H1

end Middle848

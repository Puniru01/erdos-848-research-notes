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

-- Adapted for the Goldbach desk from the Left to Solve project.
-- Source: github.com/lefttosolve2/open-math-agents
-- Commit: fafcc65e3c617d3fb267f3ccb68e9efdf6c6c1d9
-- R1 reductions and proofs, including work of marcusbuffett, zzzfu411,
-- Deldor14, MacchaCat, mattdorman and the contributors credited upstream.
-- Uses mathematical work by Alex Chengyu Li and Mehtaab Sawhney.
-- The upstream sieve credits Raymond Jung, Claude Opus 4.5, GPT-5.2 Pro,
-- Gemini 3.0 and Aristotle. See the pinned sources for individual credits.
-- Apache-2.0. This version combines files, isolates names, and connects
-- the positive closed interval to the published range convention.
-- Copyright 2026 Guillaume Baud and the Left to Solve contributors.
-- Formal Conjectures statements copyright The Formal Conjectures Authors.

namespace Erdos848

def NonSquarefreeProductProp (A : Finset ℕ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ¬ Squarefree (a * b + 1)

def A₇ (N : ℕ) : Finset ℕ :=
  (Finset.range N).filter fun n => n % 25 = 7

def Erdos848For (N : ℕ) : Prop :=
  ∀ A : Finset ℕ, A ⊆ Finset.range N → NonSquarefreeProductProp A →
    A.card ≤ (A₇ N).card

end Erdos848

section

open Finset Erdos848
namespace OMA.R_Erdos848_erdos_848_R1

def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n ≤ 5000000 → ∃ c : ℕ → ℕ,
  (∀ x ∈ Icc 1 n, ¬ Squarefree (x*x+1) → c x ∈ (Icc 1 n).filter (fun i => i % 25 = 7)) ∧
  ∀ x ∈ Icc 1 n, ¬ Squarefree (x*x+1) → ∀ y ∈ Icc 1 n, ¬ Squarefree (y*y+1) →
    x ≠ y → c x = c y → Squarefree (x*y+1)

def H2 : Prop := ∀ n : ℕ, 5000000 < n → ∀ A : Finset ℕ, A ⊆ Icc 1 n →
  NonSquarefreeProductProp A → (∃ x ∈ A, x % 25 ≠ 7) → (∃ y ∈ A, y % 25 ≠ 18) →
  A.card ≤ ((Icc 1 n).filter (fun i => i % 25 = 7)).card

theorem main : H1 → H2 → (∀ n : ℕ, Erdos848For n) := by
  intro colourings tail N A hA hv
  have hx0 {x : ℕ} (hx : x ∈ A) : 0 < x := by
    by_contra! hx0
    have he : x = 0 := by omega
    simpa [he] using hv x hx x hx
  have hpos : A ⊆ Icc 1 (N-1) := by
    intro x hx
    exact mem_Icc.mpr ⟨hx0 hx, by have := mem_range.mp (hA hx); omega⟩
  have same : (Icc 1 (N-1)).filter (fun i => i % 25 = 7) = A₇ N := by
    ext x
    simp only [A₇, mem_filter, mem_Icc, mem_range]
    omega
  by_cases small : N-1 ≤ 5000000
  · by_cases nonempty : 1 ≤ N-1
    · obtain ⟨c, hc, hs⟩ := colourings (N-1) nonempty small
      rw [← same]
      apply card_le_card_of_injOn c
      · intro x hx
        exact hc x (hpos hx) (hv x hx x hx)
      · intro x hx y hy heq
        by_contra hne
        exact hv x hx y hy (hs x (hpos hx) (hv x hx x hx) y (hpos hy) (hv y hy y hy) hne heq)
    · have hEmpty : A = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx => by
        have := mem_Icc.mp (hpos hx)
        omega
      simp [hEmpty]
  by_cases h7 : ∃ x ∈ A, x % 25 ≠ 7
  · by_cases h18 : ∃ y ∈ A, y % 25 ≠ 18
    · simpa only [same] using tail (N-1) (by omega) A hpos hv h7 h18
    · apply card_le_card_of_injOn (fun x : ℕ => x-11)
      · intro x hx
        have hr : x % 25 = 18 := by by_contra h; exact h18 ⟨x,hx,h⟩
        have hlt := mem_range.mp (hA hx)
        change x-11 ∈ (range N).filter (fun i => i % 25 = 7)
        exact mem_filter.mpr ⟨mem_range.mpr (by omega), by omega⟩
      · intro x hx y hy heq
        have hr : x % 25 = 18 := by by_contra h; exact h18 ⟨x,hx,h⟩
        have hs : y % 25 = 18 := by by_contra h; exact h18 ⟨y,hy,h⟩
        change x-11 = y-11 at heq
        omega
  · exact card_le_card fun x hx => mem_filter.mpr ⟨hA hx, by by_contra h; exact h7 ⟨x,hx,h⟩⟩

end OMA.R_Erdos848_erdos_848_R1

end

section

namespace OMA.R_Erdos848_erdos_848_R1_H2_R1
open Finset

def H1 : Prop := open scoped Classical in
  ∀ N : ℕ, 5000000 < N → N < 160000000 → ∀ W : Finset ℕ,
    let key := fun x : ℕ => (if x % 25 = 7 then 4 else if x % 25 = 18 then 8 else 0) + x % 4
    W ⊆ Icc 1 N → W.card ≤ 12 → Set.InjOn key (W : Set ℕ) →
    (∀ u ∈ W, ∀ v ∈ W, ¬ Squarefree (u*v+1)) →
    (∃ u ∈ W, u % 25 ≠ 7) → (∃ v ∈ W, v % 25 ≠ 18) →
    ((Icc 1 N).filter fun x =>
      ¬ Squarefree (x*x+1) ∧ (∀ w ∈ W, ¬ Squarefree (x*w+1)) ∧
      ∃ w ∈ W, key w = key x ∧ w ≤ x).card ≤ ((Icc 1 N).filter fun x => x % 25 = 7).card

def H2 : Prop := open scoped Classical in
  ∀ N : ℕ, 160000000 ≤ N → ∀ W : Finset ℕ,
    let key := fun x : ℕ => (if x % 25 = 7 then 4 else if x % 25 = 18 then 8 else 0) + x % 4
    W ⊆ Icc 1 N → W.card ≤ 12 → Set.InjOn key (W : Set ℕ) →
    (∀ u ∈ W, ∀ v ∈ W, ¬ Squarefree (u*v+1)) →
    (∃ u ∈ W, u % 25 ≠ 7) → (∃ v ∈ W, v % 25 ≠ 18) →
    ((Icc 1 N).filter fun x =>
      ¬ Squarefree (x*x+1) ∧ (∀ w ∈ W, ¬ Squarefree (x*w+1)) ∧
      ∃ w ∈ W, key w = key x ∧ w ≤ x).card ≤ ((Icc 1 N).filter fun x => x % 25 = 7).card

theorem main : H1 → H2 → OMA.R_Erdos848_erdos_848_R1.H2 := by
  classical
  intro low high N cutoff A sub adm mixed7 mixed18
  let key := fun x : ℕ => (if x % 25 = 7 then 4 else if x % 25 = 18 then 8 else 0) + x % 4
  let W := A.filter fun x => ∀ y ∈ A, key y = key x → x ≤ y
  have subW : W ⊆ A := filter_subset _ _
  have injW : Set.InjOn key (W : Set ℕ) := by
    intro x hx y hy eq
    exact le_antisymm ((mem_filter.mp hx).2 y (subW hy) eq.symm)
      ((mem_filter.mp hy).2 x (subW hx) eq)
  have rep (x : ℕ) (hx : x ∈ A) : ∃ w ∈ W, key w = key x ∧ w ≤ x := by
    let S := A.filter fun y => key y = key x
    have hxs : x ∈ S := mem_filter.mpr ⟨hx,rfl⟩
    let w := S.min' ⟨x,hxs⟩
    have hw : w ∈ S := min'_mem _ _
    obtain ⟨hwa,hkey⟩ := mem_filter.mp hw
    refine ⟨w,mem_filter.mpr ⟨hwa,?_⟩,hkey,min'_le _ x hxs⟩
    intro y hy heq
    exact min'_le S y (mem_filter.mpr ⟨hy,heq.trans hkey⟩)
  have cardW : W.card ≤ 12 := by
    calc W.card ≤ (range 12).card := by
          apply card_le_card_of_injOn key _ injW
          intro x _
          apply mem_range.mpr
          dsimp [key]
          split_ifs <;> omega
         _ = 12 := card_range _
  have same {x y : ℕ} (eq : key x = key y) :
      (x % 25 = 7 ↔ y % 25 = 7) ∧ (x % 25 = 18 ↔ y % 25 = 18) := by
    dsimp [key] at eq
    split_ifs at eq <;> omega
  have mw7 : ∃ x ∈ W, x % 25 ≠ 7 := by
    obtain ⟨x,hx,hr⟩ := mixed7
    obtain ⟨w,hw,hk,_⟩ := rep x hx
    exact ⟨w,hw,fun h => hr ((same hk).1.mp h)⟩
  have mw18 : ∃ x ∈ W, x % 25 ≠ 18 := by
    obtain ⟨x,hx,hr⟩ := mixed18
    obtain ⟨w,hw,hk,_⟩ := rep x hx
    exact ⟨w,hw,fun h => hr ((same hk).2.mp h)⟩
  have pairs : ∀ u ∈ W, ∀ v ∈ W, ¬ Squarefree (u*v+1) :=
    fun u hu v hv => adm u (subW hu) v (subW hv)
  let C := (Icc 1 N).filter fun x =>
    ¬ Squarefree (x*x+1) ∧ (∀ w ∈ W, ¬ Squarefree (x*w+1)) ∧
    ∃ w ∈ W, key w = key x ∧ w ≤ x
  have bound : A.card ≤ C.card := by
    apply card_le_card
    intro x hx
    exact mem_filter.mpr ⟨sub hx,adm x hx x hx,fun w hw => adm x hx w (subW hw),rep x hx⟩
  apply bound.trans
  by_cases h : N < 160000000
  · exact low N cutoff h W (subW.trans sub) cardW injW pairs mw7 mw18
  · exact high N (by omega) W (subW.trans sub) cardW injW pairs mw7 mw18

end OMA.R_Erdos848_erdos_848_R1_H2_R1

end

section

namespace OMA.R_Erdos848_erdos_848_R1_H2_R1_H2_R1
open Finset Classical

def H1 : Prop := open scoped Classical in ∀ N : ℕ, 160000000≤N → N<2^2300 →
  let badCount (P : ℕ → Prop) [DecidablePred P] (b : ℕ) := ((Icc 1 N).filter (fun a => P a ∧ ¬ Squarefree (a*b+1))).card
  let Witness (b : ℕ) := b∈Icc 1 N ∧ ¬ Squarefree (b*b+1)
  let c7 := ((Icc 1 N).filter (fun a => (Nat.mod a 25)=7)).card
  ∀ b b', Witness b → b % 25 = 7 → Witness b' → b' % 25 = 18 →
    badCount (fun a => a % 25 = 18) b + badCount (fun a => a % 25 = 7) b' ≤ c7

def H2 : Prop := open scoped Classical in ∀ N : ℕ, 2^2300≤N →
  let badCount (P : ℕ → Prop) [DecidablePred P] (b : ℕ) := ((Icc 1 N).filter (fun a => P a ∧ ¬ Squarefree (a*b+1))).card
  let Witness (b : ℕ) := b∈Icc 1 N ∧ ¬ Squarefree (b*b+1)
  let c7 := ((Icc 1 N).filter (fun a => (Nat.mod a 25)=7)).card
  ∀ b b', Witness b → b % 25 = 7 → Witness b' → b' % 25 = 18 →
    badCount (fun a => a % 25 = 18) b + badCount (fun a => a % 25 = 7) b' ≤ c7

def H3 : Prop := open scoped Classical in ∀ N : ℕ, 160000000≤N →
  let IsStar (a : ℕ) : Prop := a % 25 ≠ 7 ∧ a % 25 ≠ 18
  let badCount (P : ℕ → Prop) [DecidablePred P] (b : ℕ) := ((Icc 1 N).filter (fun a => P a ∧ ¬ Squarefree (a*b+1))).card
  let vCount (P : ℕ → Prop) [DecidablePred P] := ((Icc 1 N).filter (fun a => P a ∧ ¬ Squarefree (a*a+1))).card
  let lemCCount (b : ℕ) := ((Icc 1 N).filter (fun a => IsStar a ∧ ¬ Squarefree (a*a+1) ∧ ¬ Squarefree (a*b+1))).card
  let Witness (b : ℕ) := b∈Icc 1 N ∧ ¬ Squarefree (b*b+1)
  let c7 := ((Icc 1 N).filter (fun a => (Nat.mod a 25)=7)).card
  (∀ b, Witness b → IsStar b → b % 2 = 0 →
    badCount (fun a => a % 25 = 7 ∨ a % 25 = 18) b + lemCCount b ≤ c7) ∧
  (∀ b₁ b₃, Witness b₁ → IsStar b₁ → b₁ % 4 = 1 → Witness b₃ → IsStar b₃ → b₃ % 4 = 3 →
    badCount (fun a => (a % 25 = 7 ∨ a % 25 = 18) ∧ (a % 4 = 1 ∨ a % 2 = 0)) b₁ +
    badCount (fun a => (a % 25 = 7 ∨ a % 25 = 18) ∧ a % 4 = 3) b₃ +
    vCount (fun x => IsStar x ∧ x % 2 = 1) ≤ c7)

def H4 : Prop := open scoped Classical in ∀ N : ℕ, 160000000≤N →
  let IsStar (a : ℕ) : Prop := a % 25 ≠ 7 ∧ a % 25 ≠ 18
  let classCount (P : ℕ → Prop) [DecidablePred P] := ((Icc 1 N).filter P).card
  let badCount (P : ℕ → Prop) [DecidablePred P] (b : ℕ) := ((Icc 1 N).filter (fun a => P a ∧ ¬ Squarefree (a*b+1))).card
  let vCount (P : ℕ → Prop) [DecidablePred P] := ((Icc 1 N).filter (fun a => P a ∧ ¬ Squarefree (a*a+1))).card
  let Witness (b : ℕ) := b∈Icc 1 N ∧ ¬ Squarefree (b*b+1)
  let c7 := ((Icc 1 N).filter (fun a => (Nat.mod a 25)=7)).card
  (∀ b r, Witness b → IsStar b → b % 4 = r → (r = 1 ∨ r = 3) →
    classCount (fun a => (a % 25 = 7 ∨ a % 25 = 18) ∧ a % 4 = 4 - r) +
    badCount (fun a => (a % 25 = 7 ∨ a % 25 = 18) ∧ a % 4 = r) b +
    vCount (fun x => IsStar x ∧ x % 4 = r) ≤ c7) ∧
  (∀ b b' r, Witness b → IsStar b → b % 4 = r → (r = 1 ∨ r = 3) →
    Witness b' → b' % 25 = 7 → b' % 2 = 0 →
    classCount (fun a => a % 25 = 7 ∧ a % 4 = 4 - r) +
    badCount (fun a => a % 25 = 7 ∧ (a % 4 = r ∨ a % 2 = 0)) b +
    badCount (fun a => a % 25 = 18) b' +
    vCount (fun x => IsStar x ∧ x % 4 = r) ≤ c7) ∧
  (∀ b b' r, Witness b → IsStar b → b % 4 = r → (r = 1 ∨ r = 3) →
    Witness b' → b' % 25 = 18 → b' % 2 = 0 →
    classCount (fun a => a % 25 = 18 ∧ a % 4 = 4 - r) +
    badCount (fun a => a % 25 = 18 ∧ (a % 4 = r ∨ a % 2 = 0)) b +
    badCount (fun a => a % 25 = 7) b' +
    vCount (fun x => IsStar x ∧ x % 4 = r) ≤ c7)

theorem mod_for_omega (a b : ℕ) : Nat.mod a b = a % b := rfl

lemma card_le_two {A : Finset ℕ} (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q]
    (h : ∀ a ∈ A, P a ∨ Q a) : A.card ≤ (A.filter P).card + (A.filter Q).card := by
  calc A.card ≤ (A.filter P ∪ A.filter Q).card := by
        apply card_le_card; intro a ha
        rcases h a ha with hp | hq
        · exact mem_union_left _ (mem_filter.mpr ⟨ha, hp⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨ha, hq⟩)
    _ ≤ _ := card_union_le _ _

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos848_erdos_848_R1_H2_R1.H2 := by
  classical
  intro low high mixed single N hN W
  obtain ⟨pcaseII,pcaseIII1⟩ := mixed N hN
  obtain ⟨pcaseIII2a,pcaseIII2b7,pcaseIII2b18⟩ := single N hN
  intro key subW _size _inj compat _mixed7 _mixed18
  let A := (Icc 1 N).filter fun x =>
    ¬ Squarefree (x*x+1) ∧ (∀ w ∈ W, ¬ Squarefree (x*w+1)) ∧ ∃ w ∈ W, key w=key x ∧ w≤x
  change A.card ≤ _
  have represented (x : ℕ) (hx : x∈A) : ∃ w∈W,key w=key x := by
    obtain ⟨w,hw,e,_⟩ := (mem_filter.mp hx).2.2.2
    exact ⟨w,hw,e⟩
  let rep (x : ℕ) := if hx : x∈A then (represented x hx).choose else x
  have repFacts {x : ℕ} (hx : x∈A) : rep x∈W ∧ key (rep x)=key x := by
    simpa only [rep,dif_pos hx] using (represented x hx).choose_spec
  have repr {x : ℕ} (hx : x∈A) : ((Nat.mod (rep x) 25)=7 ↔ (Nat.mod x 25)=7) ∧
      ((Nat.mod (rep x) 25)=18 ↔ (Nat.mod x 25)=18) ∧ (Nat.mod (rep x) 4)=(Nat.mod x 4) ∧ (Nat.mod (rep x) 2)=(Nat.mod x 2) := by
    simp only [mod_for_omega]
    have eq := (repFacts hx).2
    dsimp only [key] at eq
    split_ifs at eq <;> omega
  have diag {x : ℕ} (hx : x∈A) := (mem_filter.mp hx).2.1
  have edge {x b : ℕ} (hx : x∈A) (hb : b∈A) := (mem_filter.mp hx).2.2.1 (rep b) (repFacts hb).1
  have hsub : A ⊆ Icc 1 N := filter_subset _ _
  let IsStar (a : ℕ) : Prop := a % 25 ≠ 7 ∧ a % 25 ≠ 18
  let classCount (P : ℕ → Prop) [DecidablePred P] := ((Icc 1 N).filter P).card
  let badCount (P : ℕ → Prop) [DecidablePred P] (b : ℕ) := ((Icc 1 N).filter (fun a => P a ∧ ¬ Squarefree (a*rep b+1))).card
  let vCount (P : ℕ → Prop) [DecidablePred P] := ((Icc 1 N).filter (fun a => P a ∧ ¬ Squarefree (a*a+1))).card
  let lemCCount (b : ℕ) := ((Icc 1 N).filter (fun a => IsStar a ∧ ¬ Squarefree (a*a+1) ∧ ¬ Squarefree (a*rep b+1))).card
  let Witness (b : ℕ) := b∈Icc 1 N ∧ ¬ Squarefree (b*b+1)
  let c7 := ((Icc 1 N).filter (fun a => (Nat.mod a 25)=7)).card
  change A.card ≤ c7
  have caseIb : ∀ b b', (fun b => b∈A) b → b % 25 = 7 → (fun b => b∈A) b' → b' % 25 = 18 →
    badCount (fun a => a % 25 = 18) b + badCount (fun a => a % 25 = 7) b' ≤ c7 := by
    intro b b' hb h7 hb' h18
    have orig (b b' : ℕ) (hb : Witness b) (h7 : (Nat.mod b 25)=7) (hb' : Witness b') (h18 : (Nat.mod b' 25)=18) :
        ((Icc 1 N).filter (fun a => (Nat.mod a 25)=18 ∧ ¬Squarefree (a*b+1))).card +
        ((Icc 1 N).filter (fun a => (Nat.mod a 25)=7 ∧ ¬Squarefree (a*b'+1))).card ≤ c7 := by
      by_cases h : N<2^2300
      · exact low N hN h b b' hb h7 hb' h18
      · exact high N (by omega) b b' hb h7 hb' h18
    apply orig (rep b) (rep b')
    all_goals first
      | exact ⟨subW (repFacts hb).1,compat _ (repFacts hb).1 _ (repFacts hb).1⟩
      | exact ⟨subW (repFacts hb').1,compat _ (repFacts hb').1 _ (repFacts hb').1⟩
      | exact (repr hb).1.mpr h7
      | exact (repr hb').2.1.mpr h18
      | exact (repr hb').1.mpr h7
      | exact ⟨fun h => hs.1 ((repr hb).1.mp h),fun h => hs.2 ((repr hb).2.1.mp h)⟩
      | exact ⟨fun h => hs'.1 ((repr hb').1.mp h),fun h => hs'.2 ((repr hb').2.1.mp h)⟩
      | exact (repr hb).2.2.1.trans he
      | exact (repr hb).2.2.2.trans he
      | exact (repr hb').2.2.1.trans he'
      | exact (repr hb').2.2.2.trans he'
      | exact hr
  have caseII : ∀ b, (fun b => b∈A) b → IsStar b → b % 2 = 0 →
    badCount (fun a => a % 25 = 7 ∨ a % 25 = 18) b + lemCCount b ≤ c7 := by
    intro b hb hs he
    apply pcaseII (rep b)
    all_goals first
      | exact ⟨subW (repFacts hb).1,compat _ (repFacts hb).1 _ (repFacts hb).1⟩
      | exact ⟨subW (repFacts hb').1,compat _ (repFacts hb').1 _ (repFacts hb').1⟩
      | exact (repr hb).1.mpr h7
      | exact (repr hb').2.1.mpr h18
      | exact (repr hb').1.mpr h7
      | exact ⟨fun h => hs.1 ((repr hb).1.mp h),fun h => hs.2 ((repr hb).2.1.mp h)⟩
      | exact ⟨fun h => hs'.1 ((repr hb').1.mp h),fun h => hs'.2 ((repr hb').2.1.mp h)⟩
      | exact (repr hb).2.2.1.trans he
      | exact (repr hb).2.2.2.trans he
      | exact (repr hb').2.2.1.trans he'
      | exact (repr hb').2.2.2.trans he'
      | exact hr
  have caseIII1 : ∀ b₁ b₃, (fun b => b∈A) b₁ → IsStar b₁ → b₁ % 4 = 1 → (fun b => b∈A) b₃ → IsStar b₃ → b₃ % 4 = 3 →
    badCount (fun a => (a % 25 = 7 ∨ a % 25 = 18) ∧ (a % 4 = 1 ∨ a % 2 = 0)) b₁ +
    badCount (fun a => (a % 25 = 7 ∨ a % 25 = 18) ∧ a % 4 = 3) b₃ +
    vCount (fun x => IsStar x ∧ x % 2 = 1) ≤ c7 := by
    intro b b' hb hs he hb' hs' he'
    apply pcaseIII1 (rep b) (rep b')
    all_goals first
      | exact ⟨subW (repFacts hb).1,compat _ (repFacts hb).1 _ (repFacts hb).1⟩
      | exact ⟨subW (repFacts hb').1,compat _ (repFacts hb').1 _ (repFacts hb').1⟩
      | exact (repr hb).1.mpr h7
      | exact (repr hb').2.1.mpr h18
      | exact (repr hb').1.mpr h7
      | exact ⟨fun h => hs.1 ((repr hb).1.mp h),fun h => hs.2 ((repr hb).2.1.mp h)⟩
      | exact ⟨fun h => hs'.1 ((repr hb').1.mp h),fun h => hs'.2 ((repr hb').2.1.mp h)⟩
      | exact (repr hb).2.2.1.trans he
      | exact (repr hb).2.2.2.trans he
      | exact (repr hb').2.2.1.trans he'
      | exact (repr hb').2.2.2.trans he'
      | exact hr
  have caseIII2a : ∀ b r, (fun b => b∈A) b → IsStar b → b % 4 = r → (r = 1 ∨ r = 3) →
    classCount (fun a => (a % 25 = 7 ∨ a % 25 = 18) ∧ a % 4 = 4 - r) +
    badCount (fun a => (a % 25 = 7 ∨ a % 25 = 18) ∧ a % 4 = r) b +
    vCount (fun x => IsStar x ∧ x % 4 = r) ≤ c7 := by
    intro b r hb hs he hr
    apply pcaseIII2a (rep b) r
    all_goals first
      | exact ⟨subW (repFacts hb).1,compat _ (repFacts hb).1 _ (repFacts hb).1⟩
      | exact ⟨subW (repFacts hb').1,compat _ (repFacts hb').1 _ (repFacts hb').1⟩
      | exact (repr hb).1.mpr h7
      | exact (repr hb').2.1.mpr h18
      | exact (repr hb').1.mpr h7
      | exact ⟨fun h => hs.1 ((repr hb).1.mp h),fun h => hs.2 ((repr hb).2.1.mp h)⟩
      | exact ⟨fun h => hs'.1 ((repr hb').1.mp h),fun h => hs'.2 ((repr hb').2.1.mp h)⟩
      | exact (repr hb).2.2.1.trans he
      | exact (repr hb).2.2.2.trans he
      | exact (repr hb').2.2.1.trans he'
      | exact (repr hb').2.2.2.trans he'
      | exact hr
  have caseIII2b7 : ∀ b b' r, (fun b => b∈A) b → IsStar b → b % 4 = r → (r = 1 ∨ r = 3) →
    (fun b => b∈A) b' → b' % 25 = 7 → b' % 2 = 0 →
    classCount (fun a => a % 25 = 7 ∧ a % 4 = 4 - r) +
    badCount (fun a => a % 25 = 7 ∧ (a % 4 = r ∨ a % 2 = 0)) b +
    badCount (fun a => a % 25 = 18) b' +
    vCount (fun x => IsStar x ∧ x % 4 = r) ≤ c7 := by
    intro b b' r hb hs he hr hb' h7 he'
    apply pcaseIII2b7 (rep b) (rep b') r
    all_goals first
      | exact ⟨subW (repFacts hb).1,compat _ (repFacts hb).1 _ (repFacts hb).1⟩
      | exact ⟨subW (repFacts hb').1,compat _ (repFacts hb').1 _ (repFacts hb').1⟩
      | exact (repr hb).1.mpr h7
      | exact (repr hb').2.1.mpr h18
      | exact (repr hb').1.mpr h7
      | exact ⟨fun h => hs.1 ((repr hb).1.mp h),fun h => hs.2 ((repr hb).2.1.mp h)⟩
      | exact ⟨fun h => hs'.1 ((repr hb').1.mp h),fun h => hs'.2 ((repr hb').2.1.mp h)⟩
      | exact (repr hb).2.2.1.trans he
      | exact (repr hb).2.2.2.trans he
      | exact (repr hb').2.2.1.trans he'
      | exact (repr hb').2.2.2.trans he'
      | exact hr
  have caseIII2b18 : ∀ b b' r, (fun b => b∈A) b → IsStar b → b % 4 = r → (r = 1 ∨ r = 3) →
    (fun b => b∈A) b' → b' % 25 = 18 → b' % 2 = 0 →
    classCount (fun a => a % 25 = 18 ∧ a % 4 = 4 - r) +
    badCount (fun a => a % 25 = 18 ∧ (a % 4 = r ∨ a % 2 = 0)) b +
    badCount (fun a => a % 25 = 7) b' +
    vCount (fun x => IsStar x ∧ x % 4 = r) ≤ c7 := by
    intro b b' r hb hs he hr hb' h18 he'
    apply pcaseIII2b18 (rep b) (rep b') r
    all_goals first
      | exact ⟨subW (repFacts hb).1,compat _ (repFacts hb).1 _ (repFacts hb).1⟩
      | exact ⟨subW (repFacts hb').1,compat _ (repFacts hb').1 _ (repFacts hb').1⟩
      | exact (repr hb).1.mpr h7
      | exact (repr hb').2.1.mpr h18
      | exact (repr hb').1.mpr h7
      | exact ⟨fun h => hs.1 ((repr hb).1.mp h),fun h => hs.2 ((repr hb).2.1.mp h)⟩
      | exact ⟨fun h => hs'.1 ((repr hb').1.mp h),fun h => hs'.2 ((repr hb').2.1.mp h)⟩
      | exact (repr hb).2.2.1.trans he
      | exact (repr hb).2.2.2.trans he
      | exact (repr hb').2.2.1.trans he'
      | exact (repr hb').2.2.2.trans he'
      | exact hr
  have filter_le_bad {b : ℕ} (hb : b ∈ A)
      (P : ℕ → Prop) [DecidablePred P] : (A.filter P).card ≤ badCount P b := by
    apply card_le_card; intro a ha
    rw [mem_filter] at ha
    exact mem_filter.mpr ⟨hsub ha.1, ha.2, edge ha.1 hb⟩

  have filter_le_class (P : ℕ → Prop) [DecidablePred P] :
      (A.filter P).card ≤ classCount P := by
    apply card_le_card; intro a ha
    rw [mem_filter] at ha
    exact mem_filter.mpr ⟨hsub ha.1, ha.2⟩

  have filter_le_v (P : ℕ → Prop) [DecidablePred P] :
      (A.filter P).card ≤ vCount P := by
    apply card_le_card; intro a ha
    rw [mem_filter] at ha
    exact mem_filter.mpr ⟨hsub ha.1, ha.2, diag ha.1⟩

  have class7_eq_c7 : classCount (fun a => (Nat.mod a 25)=7)=c7 := rfl
  have class18_le_c7 : classCount (fun a => (Nat.mod a 25)=18) ≤ c7 := by
    apply card_le_card_of_injOn (fun a => a-11)
    · intro a ha; simp only [coe_filter,Set.mem_ofPred_eq,mem_Icc,mod_for_omega] at ha ⊢
      exact ⟨⟨by omega,by omega⟩,by omega⟩
    · intro a ha b hb h
      simp only [coe_filter,Set.mem_ofPred_eq,mem_Icc,mod_for_omega] at ha hb
      change a-11=b-11 at h
      omega
  
  have hsplit : A.card ≤ (A.filter (fun a => a % 25 = 7 ∨ a % 25 = 18)).card +
      (A.filter IsStar).card :=
    card_le_two _ _ (fun a _ => by dsimp [IsStar]; omega)
  by_cases hII : ∃ b ∈ A, IsStar b ∧ b % 2 = 0
  · 
    obtain ⟨b, hb, hbs, hbe⟩ := hII
    have h1 := filter_le_bad hb (fun a => a % 25 = 7 ∨ a % 25 = 18)
    have h2 : (A.filter IsStar).card ≤ lemCCount b := by
      apply card_le_card; intro x hx
      rw [mem_filter] at hx
      exact mem_filter.mpr ⟨hsub hx.1, hx.2, diag hx.1, edge hx.1 hb⟩
    have := caseII b (hb) hbs hbe
    omega
  push Not at hII
  
  have hodd : ∀ x ∈ A, IsStar x → x % 2 = 1 := fun x hx hs => by
    have := hII x hx hs; omega
  by_cases hIII1 : ∃ b₁ ∈ A, ∃ b₃ ∈ A, IsStar b₁ ∧ b₁ % 4 = 1 ∧ IsStar b₃ ∧ b₃ % 4 = 3
  · 
    obtain ⟨b₁, hb₁, b₃, hb₃, hs₁, hr₁, hs₃, hr₃⟩ := hIII1
    have hA78 : (A.filter (fun a => a % 25 = 7 ∨ a % 25 = 18)).card ≤
        badCount (fun a => (a % 25 = 7 ∨ a % 25 = 18) ∧ (a % 4 = 1 ∨ a % 2 = 0)) b₁ +
        badCount (fun a => (a % 25 = 7 ∨ a % 25 = 18) ∧ a % 4 = 3) b₃ := by
      have := card_le_two (A := A.filter (fun a => a % 25 = 7 ∨ a % 25 = 18))
        (fun a => a % 4 = 1 ∨ a % 2 = 0) (fun a => a % 4 = 3) (fun a _ => by omega)
      have unionBound := this
      have subbound (P : ℕ → Prop) [DecidablePred P] :
          ((A.filter (fun a => (Nat.mod a 25)=7 ∨ (Nat.mod a 25)=18)).filter P).card ≤
            (A.filter (fun a => ((Nat.mod a 25)=7 ∨ (Nat.mod a 25)=18) ∧ P a)).card := by
        apply card_le_card; intro a ha
        obtain ⟨ha,hp⟩ := mem_filter.mp ha
        obtain ⟨ha,hc⟩ := mem_filter.mp ha
        exact mem_filter.mpr ⟨ha,hc,hp⟩
      have c₁ := subbound (fun a => (Nat.mod a 4)=1 ∨ (Nat.mod a 2)=0)
      have c₂ := subbound (fun a => (Nat.mod a 4)=3)
      simp only [mod_for_omega] at unionBound c₁ c₂
      have e1 := filter_le_bad hb₁ (fun a => (a % 25 = 7 ∨ a % 25 = 18) ∧ (a % 4 = 1 ∨ a % 2 = 0))
      have e2 := filter_le_bad hb₃ (fun a => (a % 25 = 7 ∨ a % 25 = 18) ∧ a % 4 = 3)
      omega
    have hS : (A.filter IsStar).card ≤ vCount (fun x => IsStar x ∧ x % 2 = 1) := by
      calc (A.filter IsStar).card = (A.filter (fun x => IsStar x ∧ x % 2 = 1)).card := by
            congr 1; apply filter_congr; intro x hx
            exact ⟨fun hs => ⟨hs, hodd x hx hs⟩, fun h => h.1⟩
        _ ≤ _ := filter_le_v _
    have := caseIII1 b₁ b₃ (hb₁) hs₁ hr₁ (hb₃) hs₃ hr₃
    omega
  push Not at hIII1
  by_cases hStar : ∃ b ∈ A, IsStar b
  · 
    obtain ⟨b, hb, hbs⟩ := hStar
    set r := b % 4 with hr
    have hr13 : r = 1 ∨ r = 3 := by have := hodd b hb hbs; omega
    have hAllr : ∀ x ∈ A, IsStar x → x % 4 = r := by
      intro x hx hxs
      have hxo := hodd x hx hxs
      rcases hr13 with h1 | h3
      · by_contra hne
        exact hIII1 b hb x hx hbs (by omega) hxs (by omega)
      · by_contra hne
        exact hIII1 x hx b hb hxs (by omega) hbs (by omega)
    have hS : (A.filter IsStar).card ≤ vCount (fun x => IsStar x ∧ x % 4 = r) := by
      calc (A.filter IsStar).card = (A.filter (fun x => IsStar x ∧ x % 4 = r)).card := by
            congr 1; apply filter_congr; intro x hx
            exact ⟨fun hs => ⟨hs, hAllr x hx hs⟩, fun h => h.1⟩
        _ ≤ _ := filter_le_v _
    have hwb := hb
    by_cases hEven : ∃ b' ∈ A, (b' % 25 = 7 ∨ b' % 25 = 18) ∧ b' % 2 = 0
    · obtain ⟨b', hb', h78, hbe'⟩ := hEven
      have hwb' := hb'
      rcases h78 with h7 | h18
      · 
        have hA78 : (A.filter (fun a => a % 25 = 7 ∨ a % 25 = 18)).card ≤
            classCount (fun a => a % 25 = 7 ∧ a % 4 = 4 - r) +
            badCount (fun a => a % 25 = 7 ∧ (a % 4 = r ∨ a % 2 = 0)) b +
            badCount (fun a => a % 25 = 18) b' := by
          have c1 := card_le_two (A := A.filter (fun a => a % 25 = 7 ∨ a % 25 = 18))
            (fun a => a % 25 = 7) (fun a => a % 25 = 18) (fun a ha => (mem_filter.mp ha).2)
          have c2 := card_le_two (A := (A.filter (fun a => a % 25 = 7 ∨ a % 25 = 18)).filter (fun a => a % 25 = 7))
            (fun a => a % 4 = 4 - r) (fun a => a % 4 = r ∨ a % 2 = 0) (fun a _ => by omega)
          simp only [filter_filter] at c1 c2
          have e1 := filter_le_class (fun a => a % 25 = 7 ∧ a % 4 = 4 - r)
          have e2 := filter_le_bad hb (fun a => a % 25 = 7 ∧ (a % 4 = r ∨ a % 2 = 0))
          have e3 := filter_le_bad hb' (fun a => a % 25 = 18)
          have s1 : ((A.filter fun a => ((a % 25 = 7 ∨ a % 25 = 18) ∧ a % 25 = 7) ∧ a % 4 = 4 - r)).card ≤
              (A.filter fun a => a % 25 = 7 ∧ a % 4 = 4 - r).card :=
            card_le_card (fun a ha => by simp only [mem_filter] at ha ⊢; exact ⟨ha.1, ha.2.1.2, ha.2.2⟩)
          have s2 : ((A.filter fun a => ((a % 25 = 7 ∨ a % 25 = 18) ∧ a % 25 = 7) ∧ (a % 4 = r ∨ a % 2 = 0))).card ≤
              (A.filter fun a => a % 25 = 7 ∧ (a % 4 = r ∨ a % 2 = 0)).card :=
            card_le_card (fun a ha => by simp only [mem_filter] at ha ⊢; exact ⟨ha.1, ha.2.1.2, ha.2.2⟩)
          have s3 : ((A.filter fun a => (a % 25 = 7 ∨ a % 25 = 18) ∧ a % 25 = 18)).card ≤
              (A.filter fun a => a % 25 = 18).card :=
            card_le_card (fun a ha => by simp only [mem_filter] at ha ⊢; exact ⟨ha.1, ha.2.2⟩)
          omega
        have := caseIII2b7 b b' r hwb hbs rfl hr13 hwb' h7 hbe'
        omega
      · 
        have hA78 : (A.filter (fun a => a % 25 = 7 ∨ a % 25 = 18)).card ≤
            classCount (fun a => a % 25 = 18 ∧ a % 4 = 4 - r) +
            badCount (fun a => a % 25 = 18 ∧ (a % 4 = r ∨ a % 2 = 0)) b +
            badCount (fun a => a % 25 = 7) b' := by
          have c1 := card_le_two (A := A.filter (fun a => a % 25 = 7 ∨ a % 25 = 18))
            (fun a => a % 25 = 18) (fun a => a % 25 = 7) (fun a ha => (mem_filter.mp ha).2.symm)
          have c2 := card_le_two (A := (A.filter (fun a => a % 25 = 7 ∨ a % 25 = 18)).filter (fun a => a % 25 = 18))
            (fun a => a % 4 = 4 - r) (fun a => a % 4 = r ∨ a % 2 = 0) (fun a _ => by omega)
          simp only [filter_filter] at c1 c2
          have e1 := filter_le_class (fun a => a % 25 = 18 ∧ a % 4 = 4 - r)
          have e2 := filter_le_bad hb (fun a => a % 25 = 18 ∧ (a % 4 = r ∨ a % 2 = 0))
          have e3 := filter_le_bad hb' (fun a => a % 25 = 7)
          have s1 : ((A.filter fun a => ((a % 25 = 7 ∨ a % 25 = 18) ∧ a % 25 = 18) ∧ a % 4 = 4 - r)).card ≤
              (A.filter fun a => a % 25 = 18 ∧ a % 4 = 4 - r).card :=
            card_le_card (fun a ha => by simp only [mem_filter] at ha ⊢; exact ⟨ha.1, ha.2.1.2, ha.2.2⟩)
          have s2 : ((A.filter fun a => ((a % 25 = 7 ∨ a % 25 = 18) ∧ a % 25 = 18) ∧ (a % 4 = r ∨ a % 2 = 0))).card ≤
              (A.filter fun a => a % 25 = 18 ∧ (a % 4 = r ∨ a % 2 = 0)).card :=
            card_le_card (fun a ha => by simp only [mem_filter] at ha ⊢; exact ⟨ha.1, ha.2.1.2, ha.2.2⟩)
          have s3 : ((A.filter fun a => (a % 25 = 7 ∨ a % 25 = 18) ∧ a % 25 = 7)).card ≤
              (A.filter fun a => a % 25 = 7).card :=
            card_le_card (fun a ha => by simp only [mem_filter] at ha ⊢; exact ⟨ha.1, ha.2.2⟩)
          omega
        have := caseIII2b18 b b' r hwb hbs rfl hr13 hwb' h18 hbe'
        omega
    · 
      push Not at hEven
      have hA78 : (A.filter (fun a => a % 25 = 7 ∨ a % 25 = 18)).card ≤
          classCount (fun a => (a % 25 = 7 ∨ a % 25 = 18) ∧ a % 4 = 4 - r) +
          badCount (fun a => (a % 25 = 7 ∨ a % 25 = 18) ∧ a % 4 = r) b := by
        have c := card_le_two (A := A.filter (fun a => a % 25 = 7 ∨ a % 25 = 18))
          (fun a => a % 4 = 4 - r) (fun a => a % 4 = r) (fun a ha => by
            have ha' := mem_filter.mp ha
            have := hEven a ha'.1 ha'.2
            omega)
        simp only [filter_filter] at c
        have e1 := filter_le_class (fun a => (a % 25 = 7 ∨ a % 25 = 18) ∧ a % 4 = 4 - r)
        have e2 := filter_le_bad hb (fun a => (a % 25 = 7 ∨ a % 25 = 18) ∧ a % 4 = r)
        omega
      have := caseIII2a b r hwb hbs rfl hr13
      omega
  · 
    push Not at hStar
    have hS0 : (A.filter IsStar).card = 0 := by
      rw [card_eq_zero, filter_eq_empty_iff]; exact fun x hx => hStar x hx
    have h78 : (A.filter (fun a => a % 25 = 7 ∨ a % 25 = 18)).card ≤
        (A.filter (fun a => a % 25 = 7)).card + (A.filter (fun a => a % 25 = 18)).card := by
      have c := card_le_two (A := A.filter (fun a => a % 25 = 7 ∨ a % 25 = 18))
        (fun a => a % 25 = 7) (fun a => a % 25 = 18) (fun a ha => (mem_filter.mp ha).2)
      simp only [filter_filter] at c
      have s1 : (A.filter fun a => (a % 25 = 7 ∨ a % 25 = 18) ∧ a % 25 = 7).card ≤ (A.filter fun a => a % 25 = 7).card :=
        card_le_card (fun a ha => by simp only [mem_filter] at ha ⊢; exact ⟨ha.1, ha.2.2⟩)
      have s2 : (A.filter fun a => (a % 25 = 7 ∨ a % 25 = 18) ∧ a % 25 = 18).card ≤ (A.filter fun a => a % 25 = 18).card :=
        card_le_card (fun a ha => by simp only [mem_filter] at ha ⊢; exact ⟨ha.1, ha.2.2⟩)
      omega
    by_cases h7 : ∃ b ∈ A, b % 25 = 7
    · by_cases h18 : ∃ b' ∈ A, b' % 25 = 18
      · 
        obtain ⟨b, hb, hb7⟩ := h7
        obtain ⟨b', hb', hb18⟩ := h18
        have e1 := filter_le_bad hb (fun a => a % 25 = 18)
        have e2 := filter_le_bad hb' (fun a => a % 25 = 7)
        have := caseIb b b' (hb) hb7 (hb') hb18
        omega
      · 
        push Not at h18
        have h0 : (A.filter (fun a => a % 25 = 18)).card = 0 := by
          rw [card_eq_zero, filter_eq_empty_iff]; exact fun x hx => h18 x hx
        have e := filter_le_class (fun a => a % 25 = 7)
        have e7 : classCount (fun a => a % 25 = 7) = c7 := class7_eq_c7
        rw [e7] at e
        omega
    · 
      push Not at h7
      have h0 : (A.filter (fun a => a % 25 = 7)).card = 0 := by
        rw [card_eq_zero, filter_eq_empty_iff]; exact fun x hx => h7 x hx
      have e := filter_le_class (fun a => a % 25 = 18)
      have : classCount (fun a => a % 25 = 18) ≤ c7 := class18_le_c7
      omega

end OMA.R_Erdos848_erdos_848_R1_H2_R1_H2_R1

end

namespace Erdos848PrimeSum

noncomputable def θ (n : ℕ) : ℝ := ∑ p ∈ n.primesLE, Real.log p

theorem theta_eq_sum_primesLE_log (n : ℕ) : θ n = ∑ p ∈ n.primesLE, Real.log p := rfl

theorem theta_nonneg (n : ℕ) : 0 ≤ θ n := by
  exact Finset.sum_nonneg fun p hp => Real.log_nonneg (by
    exact_mod_cast (Nat.prime_of_mem_primesLE hp).one_lt.le)

theorem theta_le_log4_mul (n : ℕ) : θ n ≤ Real.log 4 * n := by
  have hprod : θ n = Real.log (primorial n : ℝ) := by
    rw [θ, primorial_eq_prod_primesLE, Nat.cast_prod, Real.log_prod]
    intro p hp
    exact_mod_cast (Nat.prime_of_mem_primesLE hp).ne_zero
  have hupper : (primorial n : ℝ) ≤ (4 : ℝ) ^ n := by
    exact_mod_cast primorial_le_four_pow n
  calc θ n = Real.log (primorial n : ℝ) := hprod
    _ ≤ Real.log ((4 : ℝ) ^ n) := Real.log_le_log (by exact_mod_cast primorial_pos n) hupper
    _ = Real.log 4 * n := by rw [Real.log_pow, mul_comm]

end Erdos848PrimeSum

namespace Erdos848Growth

theorem scaled_sum (n b y t r : ℝ) (hn : 1 ≤ n) (hb : b ≤ n) (hy : 1 ≤ y)
    (ht : 1 ≤ t) (hny : n ≤ 2*y*t) (hr : 0 ≤ r) (hbound : 1000000*r*t^2 ≤ n) :
    r * (2*(n+1)/y + (n*b+1)/y^2) ≤ n/50000 := by
  have hn0 : 0 ≤ n := le_trans zero_le_one hn
  have hy0 : 0 < y := lt_of_lt_of_le zero_lt_one hy
  have hyt : (1 : ℝ) ≤ y*t := by
    calc 1 = 1*1 := by norm_num
         _ ≤ y*t := mul_le_mul hy ht zero_le_one hy0.le
  have e1 : 2*(n+1)/y ≤ 8*t := by
    apply (div_le_iff₀ hy0).mpr
    nlinarith only [hny, hyt]
  have hn2 : (1 : ℝ) ≤ n*n := by
    calc 1 = 1*1 := by norm_num
         _ ≤ n*n := mul_le_mul hn hn zero_le_one hn0
  have hnb := mul_le_mul_of_nonneg_left hb hn0
  have hs := mul_self_le_mul_self hn0 hny
  have e2 : (n*b+1)/y^2 ≤ 8*t^2 := by
    apply (div_le_iff₀ (sq_pos_of_pos hy0)).mpr
    nlinarith only [hnb, hn2, hs]
  have ht2 : t ≤ t^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr ht) (le_trans zero_le_one ht)]
  have hbracket : 2*(n+1)/y + (n*b+1)/y^2 ≤ 16*t^2 := by
    linarith only [e1, e2, ht2]
  have hrterm := mul_le_mul_of_nonneg_left hbracket hr
  have hrt : 0 ≤ r*t^2 := mul_nonneg hr (sq_nonneg t)
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 50000)).mpr
  nlinarith only [hrterm, hrt, hbound]

end Erdos848Growth


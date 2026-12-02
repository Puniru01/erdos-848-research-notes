import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Group.Nat.Units
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Order.Interval.Finset.Nat

namespace Erdos848Preparation

open Finset

def reference (n : ℕ) : Finset ℕ :=
  (Icc 1 n).filter fun i => Nat.mod i 25 = 7

def property (A : Finset ℕ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ¬ Squarefree (a * b + 1)

def coloring (n : ℕ) : Prop :=
  ∃ c : ℕ → ℕ,
    (∀ x ∈ Icc 1 n, ¬ Squarefree (x*x+1) → c x ∈ reference n) ∧
    ∀ x ∈ Icc 1 n, ¬ Squarefree (x*x+1) →
      ∀ y ∈ Icc 1 n, ¬ Squarefree (y*y+1) →
        x ≠ y → c x = c y → Squarefree (x*y+1)

def mixedTail (cut : ℕ) : Prop :=
  ∀ n : ℕ, cut < n → ∀ A : Finset ℕ, A ⊆ Icc 1 n → property A →
    (∃ x ∈ A, x % 25 ≠ 7) → (∃ y ∈ A, y % 25 ≠ 18) → A.card ≤ (reference n).card

theorem reference_ok (n : ℕ) : property (reference n) := by
  intro a ha b hb hs
  have ha7 := (mem_filter.mp ha).2
  have hb7 := (mem_filter.mp hb).2
  change a % 25 = 7 at ha7
  change b % 25 = 7 at hb7
  have hm : (a*b+1) % 25 = 0 := by rw [Nat.add_mod, Nat.mul_mod, ha7, hb7]
  exact (by decide : (5 : ℕ) ≠ 1) (Nat.isUnit_iff.mp (hs 5 (Nat.dvd_of_mod_eq_zero hm)))

theorem bound_of_coloring {n : ℕ} {A : Finset ℕ} (hA : A ⊆ Icc 1 n)
    (hp : property A) (h : coloring n) : A.card ≤ (reference n).card := by
  obtain ⟨c, hc, hs⟩ := h
  apply card_le_card_of_injOn c
  · intro x hx
    exact hc x (hA hx) (hp x hx x hx)
  · intro x hx y hy he
    by_contra hne
    exact hp x hx y hy (hs x (hA hx) (hp x hx x hx) y (hA hy) (hp y hy y hy) hne he)

theorem join_ranges (cut : ℕ) (lo : ∀ n ≤ cut, coloring n) (hi : mixedTail cut) :
    ∀ n : ℕ,
      let R := (Icc 1 n).filter fun i => Nat.mod i 25 = 7
      (∀ a ∈ R, ∀ b ∈ R, ¬ Squarefree (a*b+1)) ∧
        ∀ A : Finset ℕ, A ⊆ Icc 1 n →
          (∀ a ∈ A, ∀ b ∈ A, ¬ Squarefree (a*b+1)) → A.card ≤ R.card := by
  intro n
  refine ⟨reference_ok n, ?_⟩
  intro A hA hp
  by_cases hlow : n ≤ cut
  · exact bound_of_coloring hA hp (lo n hlow)
  by_cases h7 : ∃ x ∈ A, x % 25 ≠ 7
  · by_cases h18 : ∃ y ∈ A, y % 25 ≠ 18
    · exact hi n (by omega) A hA hp h7 h18
    · apply card_le_card_of_injOn (fun x : ℕ => x - 11)
      · intro x hx
        have hm : x % 25 = 18 := by by_contra h; exact h18 ⟨x, hx, h⟩
        have hn := (mem_Icc.mp (hA hx)).2
        apply mem_filter.mpr
        exact ⟨mem_Icc.mpr ⟨by omega, by omega⟩, by change (x-11) % 25 = 7; omega⟩
      · intro x hx y hy he
        have hxm : x % 25 = 18 := by by_contra h; exact h18 ⟨x, hx, h⟩
        have hym : y % 25 = 18 := by by_contra h; exact h18 ⟨y, hy, h⟩
        change x - 11 = y - 11 at he
        omega
  · apply card_le_card
    intro x hx
    apply mem_filter.mpr
    refine ⟨hA hx, ?_⟩
    by_contra h
    exact h7 ⟨x, hx, h⟩

#print axioms join_ranges

end Erdos848Preparation

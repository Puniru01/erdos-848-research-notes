import Mathlib.Data.Nat.Squarefree
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Filter.Basic

example (h : 
    ∀ N : ℕ,
      let R := (Finset.Icc 1 N).filter fun n => Nat.mod n 25 = 7
      (∀ a ∈ R, ∀ b ∈ R, ¬ Squarefree (a * b + 1)) ∧
        ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N →
          (∀ a ∈ A, ∀ b ∈ A, ¬ Squarefree (a * b + 1)) → A.card ≤ R.card) : (
open scoped Classical in
letI := Classical.propDecidable;
open Filter in
∀ N : ℕ,
  let R := (Finset.Icc 1 N).filter (fun n => Nat.mod n 25 = 7)
  (∀ a ∈ R, ∀ b ∈ R, ¬ Squarefree (a*b+1)) ∧
    ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N →
      (∀ a ∈ A, ∀ b ∈ A, ¬ Squarefree (a*b+1)) → A.card ≤ R.card
) := by
  intro N
  obtain ⟨hR, hUpper⟩ := h N
  constructor
  · intro a ha b hb
    apply hR a
    · simpa only [Finset.mem_filter, Finset.mem_Icc] using ha
    · simpa only [Finset.mem_filter, Finset.mem_Icc] using hb
  · intro A hSub hPair
    have hu := hUpper A (by
      intro x hx
      simpa only [Finset.mem_Icc] using hSub hx) hPair
    calc
      A.card ≤ _ := hu
      _ = _ := by
        congr 1
        ext x
        simp only [Finset.mem_filter, Finset.mem_Icc]

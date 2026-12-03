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
  classical
  simpa only [Finset.filter_congr_decidable] using h

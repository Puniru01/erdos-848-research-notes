import Mathlib.Algebra.Group.Nat.Units
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat

namespace Erdos848Answer

def referenceClass (N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter fun n => Nat.mod n 25 = 7

def Admissible (N : ℕ) (A : Finset ℕ) : Prop :=
  A ⊆ Finset.Icc 1 N ∧ ∀ a ∈ A, ∀ b ∈ A, ¬ Squarefree (a * b + 1)

theorem referenceClass_admissible (N : ℕ) : Admissible N (referenceClass N) := by
  refine ⟨Finset.filter_subset _ _, ?_⟩
  intro a ha b hb hs
  have ha7 : Nat.mod a 25 = 7 := (Finset.mem_filter.mp ha).2
  have hb7 : Nat.mod b 25 = 7 := (Finset.mem_filter.mp hb).2
  have hmul : Nat.mod (a * b) 25 = Nat.mod (Nat.mod a 25 * Nat.mod b 25) 25 :=
    Nat.mul_mod a b 25
  have hadd : Nat.mod (a * b + 1) 25 = Nat.mod (Nat.mod (a * b) 25 + Nat.mod 1 25) 25 :=
    Nat.add_mod (a * b) 1 25
  have hrem : Nat.mod (a * b + 1) 25 = 0 := by
    rw [hadd, hmul, ha7, hb7]
  have hdiv : (5 : ℕ) * 5 ∣ a * b + 1 := Nat.dvd_of_mod_eq_zero hrem
  exact (by decide : (5 : ℕ) ≠ 1) (Nat.isUnit_iff.mp (hs 5 hdiv))

/-- The upper bound is the external mathematical input from Alex Chengyu Li. -/
def ExactUpperBound : Prop :=
  ∀ (N : ℕ) (A : Finset ℕ), Admissible N A → A.card ≤ (referenceClass N).card

theorem proposed_target_of_upper_bound (upper : ExactUpperBound) :
    ∀ N : ℕ,
      let R := (Finset.Icc 1 N).filter fun n => Nat.mod n 25 = 7
      (∀ a ∈ R, ∀ b ∈ R, ¬ Squarefree (a * b + 1)) ∧
        ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N →
          (∀ a ∈ A, ∀ b ∈ A, ¬ Squarefree (a * b + 1)) → A.card ≤ R.card := by
  intro N
  exact ⟨(referenceClass_admissible N).2, fun A hA h => upper N A ⟨hA, h⟩⟩

#print axioms referenceClass_admissible
#print axioms proposed_target_of_upper_bound

end Erdos848Answer

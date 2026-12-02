import BasisBridge848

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

end Erdos848Answer

namespace Erdos848Desk

variable (small : OMA.R_Erdos848_erdos_848_R1.H1) (middle : OMA.R_Erdos848_erdos_848_R1_H2_R1.H1) (high1 : OMA.R_Erdos848_erdos_848_R1_H2_R1_H2_R1.H1) (high2 : OMA.R_Erdos848_erdos_848_R1_H2_R1_H2_R1.H2) (high3 : OMA.R_Erdos848_erdos_848_R1_H2_R1_H2_R1.H3) (high4 : OMA.R_Erdos848_erdos_848_R1_H2_R1_H2_R1.H4)

include small middle high1 high2 high3 high4

theorem upper_bound (N : ℕ) (A : Finset ℕ) (hA : A ⊆ Finset.Icc 1 N)
    (h : ∀ a ∈ A, ∀ b ∈ A, ¬ Squarefree (a * b + 1)) :
    A.card ≤ ((Finset.Icc 1 N).filter fun x => Nat.mod x 25 = 7).card := by
  have hRange : A ⊆ Finset.range (N + 1) := by
    intro x hx
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp (hA hx)).2)
  have hSet : Erdos848.A₇ (N + 1) =
      (Finset.Icc 1 N).filter (fun x => Nat.mod x 25 = 7) := by
    ext x
    simp only [Erdos848.A₇, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    change (x < N + 1 ∧ x % 25 = 7) ↔ (1 ≤ x ∧ x ≤ N) ∧ x % 25 = 7
    omega
  rw [← hSet]
  exact OMA.R_Erdos848_erdos_848_R1.main small
    (OMA.R_Erdos848_erdos_848_R1_H2_R1.main middle
      (OMA.R_Erdos848_erdos_848_R1_H2_R1_H2_R1.main
        high1 high2
        high3 high4)) (N + 1) A hRange h

theorem proposed_target :
    ∀ N : ℕ,
      let R := (Finset.Icc 1 N).filter fun n => Nat.mod n 25 = 7
      (∀ a ∈ R, ∀ b ∈ R, ¬ Squarefree (a * b + 1)) ∧
        ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N →
          (∀ a ∈ A, ∀ b ∈ A, ¬ Squarefree (a * b + 1)) → A.card ≤ R.card := by
  exact Erdos848Answer.proposed_target_of_upper_bound
    (fun N A hA => upper_bound small middle high1 high2 high3 high4 N A hA.1 hA.2)

end Erdos848Desk

#print axioms Erdos848Desk.proposed_target

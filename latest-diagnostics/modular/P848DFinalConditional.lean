import P848DBase

section
variable
  (smallProof : OMA.R_Erdos848_erdos_848_R1.H1)
  (middleProof : OMA.R_Erdos848_erdos_848_R1_H2_R1.H1)
  (high1Proof : OMA.R_Erdos848_erdos_848_R1_H2_R1_H2_R1.H1)
  (high2Proof : OMA.R_Erdos848_erdos_848_R1_H2_R1_H2_R1.H2)
  (high3Proof : OMA.R_Erdos848_erdos_848_R1_H2_R1_H2_R1.H3)
  (high4Proof : OMA.R_Erdos848_erdos_848_R1_H2_R1_H2_R1.H4)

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

include smallProof middleProof high1Proof high2Proof high3Proof high4Proof in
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
  exact OMA.R_Erdos848_erdos_848_R1.main smallProof
    (OMA.R_Erdos848_erdos_848_R1_H2_R1.main middleProof
      (OMA.R_Erdos848_erdos_848_R1_H2_R1_H2_R1.main
        high1Proof high2Proof
        high3Proof high4Proof)) (N + 1) A hRange h

include smallProof middleProof high1Proof high2Proof high3Proof high4Proof in
theorem proposed_target :
    ∀ N : ℕ,
      let R := (Finset.Icc 1 N).filter fun n => Nat.mod n 25 = 7
      (∀ a ∈ R, ∀ b ∈ R, ¬ Squarefree (a * b + 1)) ∧
        ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N →
          (∀ a ∈ A, ∀ b ∈ A, ¬ Squarefree (a * b + 1)) → A.card ≤ R.card := by
  exact Erdos848Answer.proposed_target_of_upper_bound
    (fun N A hA => upper_bound smallProof middleProof high1Proof high2Proof high3Proof high4Proof N A hA.1 hA.2)

end Erdos848Desk


include smallProof middleProof high1Proof high2Proof high3Proof high4Proof in
theorem Conjectures.Erdos.P848 : (
open scoped Classical in
letI := Classical.propDecidable;
open Filter in
∀ N : ℕ,
  let R := (Finset.Icc 1 N).filter (fun n => Nat.mod n 25 = 7)
  (∀ a ∈ R, ∀ b ∈ R, ¬ Squarefree (a*b+1)) ∧
    ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N →
      (∀ a ∈ A, ∀ b ∈ A, ¬ Squarefree (a*b+1)) → A.card ≤ R.card
) := by
  have h := Erdos848Desk.proposed_target smallProof middleProof high1Proof high2Proof high3Proof high4Proof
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

end

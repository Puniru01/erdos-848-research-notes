import P848DMiddle21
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
lemma sum_inv_sq_1mod4_tail_ge401 (P2 : Finset ℕ) (hP2 : ∀ p ∈ P2, p % 4 = 1 ∧ 401 ≤ p) :
    ∑ p ∈ P2, (2 : ℝ) / (p : ℝ) ^ 2 ≤ 1 / 792 := by
  let f (m : ℕ) : ℝ := 1 / (8 * ((m : ℝ) - 1)) - 1 / (8 * (m : ℝ))
  have hf_nn : ∀ m : ℕ, 100 ≤ m → 0 ≤ f m := by
    intro m hm
    have hmR : (100 : ℝ) ≤ m := by exact_mod_cast hm
    dsimp [f]
    exact sub_nonneg.mpr (one_div_le_one_div_of_le (by linarith) (by linarith))
  have hM : ∃ M, 100 ≤ M ∧ ∀ p ∈ P2, p / 4 < M := by
    refine ⟨max 100 (P2.sup id / 4 + 1), le_max_left _ _, fun p hp => ?_⟩
    have : p ≤ P2.sup id := Finset.le_sup (f := id) hp
    have : p / 4 ≤ P2.sup id / 4 := Nat.div_le_div_right this
    omega
  obtain ⟨M, hM100, hMP⟩ := hM
  have hinj : Set.InjOn (fun p => p / 4) (P2 : Set ℕ) := by
    intro p hp q hq heq
    dsimp only at heq
    have h4p := (hP2 p hp).1
    have h4q := (hP2 q hq).1
    omega
  have hmaps : Set.MapsTo (fun p => p / 4) (P2 : Set ℕ) ((Finset.Ico 100 M) : Set ℕ) := by
    intro p hp
    have hgt := (hP2 p hp).2
    exact Finset.mem_Ico.mpr ⟨by dsimp only; omega, hMP p hp⟩
  have hterm : ∀ p ∈ P2, (2 : ℝ) / (p : ℝ) ^ 2 ≤ f (p / 4) := by
    intro p hp
    have ⟨h4p, hgt⟩ := hP2 p hp
    have hp_eq : (p : ℝ) = 4 * ((p / 4 : ℕ) : ℝ) + 1 := by exact_mod_cast (show p = 4 * (p / 4) + 1 by omega)
    have hm : (100 : ℝ) ≤ (p / 4 : ℕ) := by exact_mod_cast (show 100 ≤ p / 4 by omega)
    dsimp [f]
    rw [hp_eq]
    have h1 : (0 : ℝ) < (4 * ((p / 4 : ℕ) : ℝ) + 1) ^ 2 := by positivity
    have h2' : (0 : ℝ) < 8 * (((p / 4 : ℕ) : ℝ) - 1) := by linarith
    have h3' : (0 : ℝ) < 8 * ((p / 4 : ℕ) : ℝ) := by linarith
    rw [div_sub_div _ _ h2'.ne' h3'.ne', div_le_div_iff₀ h1 (mul_pos h2' h3')]
    nlinarith
  have htele : ∑ m ∈ Finset.Ico 100 M, f m = 1 / 792 - 1 / (8 * ((M : ℝ) - 1)) := by
    clear hMP hmaps
    induction M, hM100 using Nat.le_induction with
    | base => simp only [Finset.Ico_self, Finset.sum_empty]; norm_num
    | succ k hk ih =>
      rw [Finset.sum_Ico_succ_top hk, ih]
      dsimp [f]; push_cast; ring
  calc ∑ p ∈ P2, (2 : ℝ) / (p : ℝ) ^ 2
      ≤ ∑ p ∈ P2, f (p / 4) := Finset.sum_le_sum hterm
    _ = ∑ m ∈ P2.image (fun p => p / 4), f m := (Finset.sum_image (fun x hx y hy h => hinj hx hy h)).symm
    _ ≤ ∑ m ∈ Finset.Ico 100 M, f m := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro m hm; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hm; exact hmaps hp
        · intro m hm _; exact hf_nn m (Finset.mem_Ico.mp hm).1
    _ = 1 / 792 - 1 / (8 * ((M : ℝ) - 1)) := htele
    _ ≤ 1 / 792 := by
        have hM' : (100 : ℝ) ≤ M := by exact_mod_cast hM100
        have hpos : (0 : ℝ) < 8 * ((M : ℝ) - 1) := by linarith
        have : (0 : ℝ) ≤ 1 / (8 * ((M : ℝ) - 1)) := div_nonneg (by norm_num) hpos.le
        linarith


end OMA.P_Erdos848_R1_H2_R1_H1

end Middle848

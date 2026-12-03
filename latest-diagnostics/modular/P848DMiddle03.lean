import P848DMiddle02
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
lemma isPrimeCand32k_imp_prime {n : ℕ} (hn : n ≤ 32760) (hc : isPrimeCand32k n = true) :
    n.Prime := by
  unfold isPrimeCand32k at hc
  by_cases h2 : n < 2
  · simp [h2] at hc
  · rw [if_neg h2] at hc
    by_cases h181 : n ≤ 181
    · rw [if_pos h181] at hc
      have hchk : ∀ m : Fin 182, smallPrimes181.contains m.val = true → m.val.Prime := by decide +kernel
      exact hchk ⟨n, by omega⟩ hc
    · rw [if_neg h181] at hc
      by_contra hnp
      have hsq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
      have hm181 : n.minFac ≤ 181 := by nlinarith
      have hmp : n.minFac.Prime := Nat.minFac_prime (by omega)
      have hchk : ∀ q : Fin 182, q.val.Prime → q.val ∈ smallPrimes181 := by decide +kernel
      have hmem : n.minFac ∈ smallPrimes181 := hchk ⟨n.minFac, by omega⟩ hmp
      have hne := List.all_eq_true.mp hc n.minFac hmem
      simp only [bne_iff_ne, ne_eq] at hne
      exact hne (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n))


end OMA.P_Erdos848_R1_H2_R1_H1

end Middle848

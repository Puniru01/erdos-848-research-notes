import P848DMiddle03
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
def log2Quarter (n : ℕ) : ℕ :=
  if n < 2 then 0
  else
    let k := Nat.log2 n
    let n4 := n * n * n * n
    let base := 2 ^ (4 * k)
    if base * 8 ≤ n4 then 4 * k + 3
    else if base * 4 ≤ n4 then 4 * k + 2
    else if base * 2 ≤ n4 then 4 * k + 1
    else 4 * k

lemma two_pow_log2Quarter_le {n : ℕ} (hn : 2 ≤ n) : 2 ^ log2Quarter n ≤ n ^ 4 := by
  unfold log2Quarter
  have hnot : ¬ n < 2 := by omega
  rw [if_neg hnot]
  dsimp only
  have hn4 : n * n * n * n = n ^ 4 := by ring
  rw [hn4]
  split_ifs with h3 h2 h1
  · calc 2 ^ (4 * Nat.log2 n + 3) = 2 ^ (4 * Nat.log2 n) * 8 := by rw [pow_add]; norm_num
      _ ≤ n ^ 4 := h3
  · calc 2 ^ (4 * Nat.log2 n + 2) = 2 ^ (4 * Nat.log2 n) * 4 := by rw [pow_add]; norm_num
      _ ≤ n ^ 4 := h2
  · calc 2 ^ (4 * Nat.log2 n + 1) = 2 ^ (4 * Nat.log2 n) * 2 := by rw [pow_add]; norm_num
      _ ≤ n ^ 4 := h1
  · have hbase : 2 ^ Nat.log2 n ≤ n := Nat.log2_self_le (by omega)
    calc 2 ^ (4 * Nat.log2 n) = (2 ^ Nat.log2 n) ^ 4 := by rw [mul_comm, pow_mul]
      _ ≤ n ^ 4 := Nat.pow_le_pow_left hbase 4

def statsStep (n : ℕ) : ℕ × ℕ × ℕ :=
  if isPrimeCand32k n then
    (1, if n % 4 == 1 then 1 else 0, if n ≤ 32760 then log2Quarter n else 0)
  else (0, 0, 0)

def add3 (a b : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2)

def statsPow2 : ℕ → ℕ → ℕ × ℕ × ℕ
  | 0, start => statsStep start
  | k + 1, start => add3 (statsPow2 k start) (statsPow2 k (start + 2 ^ k))

lemma statsPow2_eq_sums (k start : ℕ) :
    (statsPow2 k start).1 = ∑ x ∈ Finset.Ico start (start + 2 ^ k), (statsStep x).1 ∧
    (statsPow2 k start).2.1 = ∑ x ∈ Finset.Ico start (start + 2 ^ k), (statsStep x).2.1 ∧
    (statsPow2 k start).2.2 = ∑ x ∈ Finset.Ico start (start + 2 ^ k), (statsStep x).2.2 := by
  induction k generalizing start with
  | zero =>
    have hIco : Finset.Ico start (start + 2 ^ 0) = {start} := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_singleton, pow_zero]; omega
    rw [hIco]; simp [statsPow2]
  | succ k ih =>
    have h1 := ih start
    have h2 := ih (start + 2 ^ k)
    have hsplit : Finset.Ico start (start + 2 ^ (k + 1)) =
        Finset.Ico start (start + 2 ^ k) ∪ Finset.Ico (start + 2 ^ k) (start + 2 ^ k + 2 ^ k) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_union, pow_succ]; omega
    have hdisj : Disjoint (Finset.Ico start (start + 2 ^ k))
        (Finset.Ico (start + 2 ^ k) (start + 2 ^ k + 2 ^ k)) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [Finset.mem_Ico] at hx1 hx2; omega
    rw [hsplit, Finset.sum_union hdisj, Finset.sum_union hdisj, Finset.sum_union hdisj]
    simp only [statsPow2, add3, h1.1, h1.2.1, h1.2.2, h2.1, h2.2.1, h2.2.2, and_self]


end OMA.P_Erdos848_R1_H2_R1_H1

end Middle848

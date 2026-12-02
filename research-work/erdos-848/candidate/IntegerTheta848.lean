import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.Primorial
import Mathlib.Tactic.NormNum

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

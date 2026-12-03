import Mathlib.Data.Nat.PrimeFin

open scoped Classical

theorem check_cert_ib_cop_10M (b : ℕ) (h4b : ¬ 4 ∣ b) :
    (if 4 ∣ b then 2 else 1) * 2 * 2 ^ (1 : ℕ).primeFactors.card ≤ 2 :=
  by simp [h4b] <;> decide +kernel

theorem check_cert_ib_cop_40M (b : ℕ) (h4b : ¬ 4 ∣ b) :
    (if 4 ∣ b then 2 else 1) * 2 * 2 ^ (1 : ℕ).primeFactors.card ≤ 2 :=
  by simp [h4b] <;> decide +kernel

theorem check_cert_ib_cop_160M (b : ℕ) (h4b : ¬ 4 ∣ b) :
    (if 4 ∣ b then 2 else 1) * 2 * 2 ^ (1 : ℕ).primeFactors.card ≤ 2 :=
  by simp [h4b] <;> decide +kernel

theorem check_cert_ib_even4_10M (b : ℕ) (h4b : 4 ∣ b) :
    (if 4 ∣ b then 2 else 1) * 2 * 2 ^ (4 : ℕ).primeFactors.card ≤ 8 :=
  by simp [h4b] <;> decide +kernel

theorem check_cert_ib_even2_10M (b : ℕ) (h4b : ¬ 4 ∣ b) :
    (if 4 ∣ b then 2 else 1) * 2 * 2 ^ (2 : ℕ).primeFactors.card ≤ 4 :=
  by simp [h4b] <;> decide +kernel

theorem check_cert_ib_even4_40M (b : ℕ) (h4b : 4 ∣ b) :
    (if 4 ∣ b then 2 else 1) * 2 * 2 ^ (4 : ℕ).primeFactors.card ≤ 8 :=
  by simp [h4b] <;> decide +kernel

theorem check_cert_ib_even2_40M (b : ℕ) (h4b : ¬ 4 ∣ b) :
    (if 4 ∣ b then 2 else 1) * 2 * 2 ^ (2 : ℕ).primeFactors.card ≤ 4 :=
  by simp [h4b] <;> decide +kernel

theorem check_cert_ib_even4_160M (b : ℕ) (h4b : 4 ∣ b) :
    (if 4 ∣ b then 2 else 1) * 2 * 2 ^ (4 : ℕ).primeFactors.card ≤ 8 :=
  by simp [h4b] <;> decide +kernel

theorem check_cert_ib_even2_160M (b : ℕ) (h4b : ¬ 4 ∣ b) :
    (if 4 ∣ b then 2 else 1) * 2 * 2 ^ (2 : ℕ).primeFactors.card ≤ 4 :=
  by simp [h4b] <;> decide +kernel

theorem check_cert_ib_div3_10M (b : ℕ) (h4b : ¬ 4 ∣ b) :
    (if 4 ∣ b then 2 else 1) * 2 * 2 ^ (3 : ℕ).primeFactors.card ≤ 4 :=
  by simp [h4b] <;> decide +kernel

theorem check_cert_ib_div3_40M (b : ℕ) (h4b : ¬ 4 ∣ b) :
    (if 4 ∣ b then 2 else 1) * 2 * 2 ^ (3 : ℕ).primeFactors.card ≤ 4 :=
  by simp [h4b] <;> decide +kernel

theorem check_cert_ib_div3_160M (b : ℕ) (h4b : ¬ 4 ∣ b) :
    (if 4 ∣ b then 2 else 1) * 2 * 2 ^ (3 : ℕ).primeFactors.card ≤ 4 :=
  by simp [h4b] <;> decide +kernel

theorem check_cert_gen_odd_10M (b : ℕ) (h4b : ¬ 4 ∣ b) :
    (if 4 ∣ b then 2 else 1) * 1 * 2 ^ (1 : ℕ).primeFactors.card ≤ 1 :=
  by simp [h4b] <;> decide +kernel

theorem check_cert_gen_odd_40M (b : ℕ) (h4b : ¬ 4 ∣ b) :
    (if 4 ∣ b then 2 else 1) * 1 * 2 ^ (1 : ℕ).primeFactors.card ≤ 1 :=
  by simp [h4b] <;> decide +kernel

theorem check_cert_gen_odd_160M (b : ℕ) (h4b : ¬ 4 ∣ b) :
    (if 4 ∣ b then 2 else 1) * 1 * 2 ^ (1 : ℕ).primeFactors.card ≤ 1 :=
  by simp [h4b] <;> decide +kernel

theorem check_cert_gen_even4_10M (b : ℕ) (h4b : 4 ∣ b) :
    (if 4 ∣ b then 2 else 1) * 1 * 2 ^ (4 : ℕ).primeFactors.card ≤ 4 :=
  by simp [h4b] <;> decide +kernel

theorem check_cert_gen_even2_10M (b : ℕ) (h4b : ¬ 4 ∣ b) :
    (if 4 ∣ b then 2 else 1) * 1 * 2 ^ (2 : ℕ).primeFactors.card ≤ 2 :=
  by simp [h4b] <;> decide +kernel

theorem check_cert_gen_even4_40M (b : ℕ) (h4b : 4 ∣ b) :
    (if 4 ∣ b then 2 else 1) * 1 * 2 ^ (4 : ℕ).primeFactors.card ≤ 4 :=
  by simp [h4b] <;> decide +kernel

theorem check_cert_gen_even2_40M (b : ℕ) (h4b : ¬ 4 ∣ b) :
    (if 4 ∣ b then 2 else 1) * 1 * 2 ^ (2 : ℕ).primeFactors.card ≤ 2 :=
  by simp [h4b] <;> decide +kernel

theorem check_cert_gen_even4_160M (b : ℕ) (h4b : 4 ∣ b) :
    (if 4 ∣ b then 2 else 1) * 1 * 2 ^ (4 : ℕ).primeFactors.card ≤ 4 :=
  by simp [h4b] <;> decide +kernel

theorem check_cert_gen_even2_160M (b : ℕ) (h4b : ¬ 4 ∣ b) :
    (if 4 ∣ b then 2 else 1) * 1 * 2 ^ (2 : ℕ).primeFactors.card ≤ 2 :=
  by simp [h4b] <;> decide +kernel

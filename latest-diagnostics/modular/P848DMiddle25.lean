import P848DMiddle24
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
theorem coprime_factor_ext {a c a' c' : ℕ}
    (pos : 0 < a * c) (eq : a * c = a' * c') (ha : a.Coprime c) (ha' : a'.Coprime c')
    (hs : a.primeFactors = a'.primeFactors) : a = a' := by
  have pos' : 0 < a' * c' := eq ▸ pos
  have ac := Nat.pos_of_mul_pos_right pos
  have av := Nat.pos_of_mul_pos_left pos
  have ac' := Nat.pos_of_mul_pos_right pos'
  have av' := Nat.pos_of_mul_pos_left pos'
  have h : a.Coprime c' := (Nat.disjoint_primeFactors (by positivity) (by positivity)).mp
    (hs ▸ ha'.disjoint_primeFactors)
  have h' : a'.Coprime c := (Nat.disjoint_primeFactors (by positivity) (by positivity)).mp
    (hs ▸ ha.disjoint_primeFactors)
  apply Nat.dvd_antisymm
  · exact h.dvd_of_dvd_mul_right (eq ▸ dvd_mul_right a c)
  · exact h'.dvd_of_dvd_mul_right (eq ▸ dvd_mul_right a' c')

theorem count_unitary_keys (b : ℕ) (bpos : 0 < b) :
    (b.divisors.filter (fun g => (Nat.gcd g (b / g)) ∣ 2)).card ≤ 2 * 2 ^ b.primeFactors.card := by
  classical
  let k (g : ℕ) := Nat.gcd g (b / g)
  let a (g : ℕ) := g / k g
  let c (g : ℕ) := (b / g) / k g
  let D := b.divisors.filter (fun g => k g ∣ 2)
  let K := (Finset.Icc 1 2) ×ˢ b.primeFactors.powerset
  let code (g : ℕ) := (k g, (a g).primeFactors)
  have gd {g : ℕ} (hg : g ∈ D) : g ∣ b := (Nat.mem_divisors.mp (Finset.mem_filter.mp hg).1).1
  have kg {g : ℕ} (hg : g ∈ D) : 0 < k g := Nat.gcd_pos_of_pos_left _ (Nat.pos_of_dvd_of_pos (gd hg) bpos)
  have ag (g : ℕ) : a g * k g = g := Nat.div_mul_cancel (Nat.gcd_dvd_left ..)
  have cg (g : ℕ) : c g * k g = b / g := Nat.div_mul_cancel (Nat.gcd_dvd_right ..)
  have B {g : ℕ} (hg : g ∈ D) : (a g * c g) * (k g * k g) = b := calc
    _ = (a g * k g) * (c g * k g) := by ring
    _ = b := by rw [ag, cg, Nat.mul_div_cancel' (gd hg)]
  have count : D.card ≤ K.card := by
    apply Finset.card_le_card_of_injOn code
    · intro g hg
      refine Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨kg hg, ?_⟩, Finset.mem_powerset.mpr ?_⟩
      · exact Nat.le_of_dvd (by decide) (Finset.mem_filter.mp hg).2
      · exact Nat.primeFactors_mono ((Nat.div_dvd_of_dvd (Nat.gcd_dvd_left ..)).trans (gd hg)) bpos.ne'
    · intro x hx y hy he
      have hk : k x = k y := congrArg Prod.fst he
      have hs : (a x).primeFactors = (a y).primeFactors := congrArg Prod.snd he
      have e : a x * c x = a y * c y := by
        apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (kg hx) (kg hx))
        rw [B hx, hk, B hy]
      have pp : 0 < a x * c x := Nat.pos_of_mul_pos_right (show 0 < (a x * c x) * (k x * k x) by rw [B hx]; exact bpos)
      have ax := coprime_factor_ext pp e (Nat.coprime_div_gcd_div_gcd (kg hx)) (Nat.coprime_div_gcd_div_gcd (kg hy)) hs
      rw [← ag x, ← ag y, ax, hk]
  simpa [K, Finset.card_product] using count

theorem count_unitary_keys_not_four_dvd {b : ℕ} (bpos : 0 < b) (h4 : ¬ 4 ∣ b) :
    (b.divisors.filter (fun g => (Nat.gcd g (b / g)) ∣ 2)).card ≤ 2 ^ b.primeFactors.card := by
  classical
  let D := b.divisors.filter (fun g => (Nat.gcd g (b / g)) ∣ 2)
  have hcop : ∀ g ∈ D, g.Coprime (b / g) := by
    intro g hg
    have hd : g ∣ b := (Nat.mem_divisors.mp (Finset.mem_filter.mp hg).1).1
    have hk2 : Nat.gcd g (b / g) ∣ 2 := (Finset.mem_filter.mp hg).2
    have hkpos : 0 < Nat.gcd g (b / g) := Nat.gcd_pos_of_pos_left _ (Nat.pos_of_dvd_of_pos hd bpos)
    have hkle : Nat.gcd g (b / g) ≤ 2 := Nat.le_of_dvd (by decide) hk2
    have hne2 : Nat.gcd g (b / g) ≠ 2 := by
      intro h2
      have h2g : 2 ∣ g := h2 ▸ Nat.gcd_dvd_left g (b / g)
      have h2bg : 2 ∣ b / g := h2 ▸ Nat.gcd_dvd_right g (b / g)
      have h4b : 4 ∣ g * (b / g) := Nat.mul_dvd_mul h2g h2bg
      rw [Nat.mul_div_cancel' hd] at h4b
      exact h4 h4b
    exact show Nat.gcd g (b / g) = 1 by omega
  have count : D.card ≤ b.primeFactors.powerset.card := by
    apply Finset.card_le_card_of_injOn Nat.primeFactors
    · intro g hg
      exact Finset.mem_powerset.mpr (Nat.primeFactors_mono (Nat.mem_divisors.mp (Finset.mem_filter.mp hg).1).1 bpos.ne')
    · intro x hx y hy hs
      have hdx : x ∣ b := (Nat.mem_divisors.mp (Finset.mem_filter.mp hx).1).1
      have hdy : y ∣ b := (Nat.mem_divisors.mp (Finset.mem_filter.mp hy).1).1
      have heq : x * (b / x) = y * (b / y) := by rw [Nat.mul_div_cancel' hdx, Nat.mul_div_cancel' hdy]
      have hpos : 0 < x * (b / x) := by rw [Nat.mul_div_cancel' hdx]; exact bpos
      exact coprime_factor_ext hpos heq (hcop x hx) (hcop y hy) hs
  simpa using count

theorem root_factor {B D R X T U : ℤ}
    (hr : D * R ^ 2 = B * T + 1) (hx : D * X ^ 2 = B * U + 1) : B ∣ (X - R) * (X + R) := by
  refine ⟨R ^ 2 * U - X ^ 2 * T, ?_⟩
  linear_combination R ^ 2 * hx - X ^ 2 * hr

theorem gcd_times_sum {B R X : ℤ} (hx : B ∣ (X - R) * (X + R)) :
    B ∣ (Int.gcd B (X - R) : ℤ) * (X + R) := by
  obtain ⟨q, hq⟩ := hx
  refine ⟨Int.gcdA B (X - R) * (X + R) + Int.gcdB B (X - R) * q, ?_⟩
  rw [Int.gcd_eq_gcd_ab]
  linear_combination Int.gcdB B (X - R) * hq

theorem roots_in_class {B D R X Y T U V : ℤ}
    (hr : D * R ^ 2 = B * T + 1) (hx : D * X ^ 2 = B * U + 1) (hy : D * Y ^ 2 = B * V + 1)
    (hg : Int.gcd B (X - R) = Int.gcd B (Y - R)) : B ∣ 2 * (Y - X) := by
  let g : ℤ := Int.gcd B (X - R)
  have h1 : B ∣ g * (X + R) := gcd_times_sum (root_factor hr hx)
  have h2 : B ∣ g * (Y + R) := by
    have hge : g = (Int.gcd B (Y - R) : ℤ) := by dsimp [g]; exact_mod_cast hg
    rw [hge]; exact gcd_times_sum (root_factor hr hy)
  have h3 : B ∣ g * (Y - X) := by
    have := dvd_sub h2 h1
    rwa [show g * (Y + R) - g * (X + R) = g * (Y - X) by ring] at this
  have h4 : B ∣ (Y - R) * (Y - X) := by
    obtain ⟨q, hq⟩ := h3
    have hge : g = (Int.gcd B (Y - R) : ℤ) := by dsimp [g]; exact_mod_cast hg
    have hdiv : g ∣ Y - R := by rw [hge]; exact Int.gcd_dvd_right ..
    obtain ⟨k, hk⟩ := hdiv
    refine ⟨k * q, ?_⟩
    linear_combination (Y - X) * hk + k * hq
  have h5 : B ∣ (X - R) * (Y - X) := by
    obtain ⟨q, hq⟩ := h3
    obtain ⟨k, hk⟩ := Int.gcd_dvd_right B (X - R)
    refine ⟨k * q, ?_⟩
    linear_combination (Y - X) * hk + k * hq
  have h6 : B ∣ (Y - X) ^ 2 := by
    have := dvd_sub h4 h5
    rwa [show (Y - R) * (Y - X) - (X - R) * (Y - X) = (Y - X) ^ 2 by ring] at this
  have h7 : B ∣ (Y - X) * (Y + X) := root_factor hx hy
  have h8 : B ∣ 2 * Y * (Y - X) := by
    have := dvd_add h6 h7
    rwa [show (Y - X) ^ 2 + (Y - X) * (Y + X) = 2 * Y * (Y - X) by ring] at this
  have h9 : B ∣ 2 * (D * Y ^ 2) * (Y - X) := by
    obtain ⟨q, hq⟩ := h8
    exact ⟨D * Y * q, by linear_combination D * Y * hq⟩
  rw [hy] at h9
  have h10 : B ∣ 2 * (B * V) * (Y - X) := ⟨2 * V * (Y - X), by ring⟩
  have h11 := dvd_sub h9 h10
  rwa [show 2 * (B * V + 1) * (Y - X) - 2 * (B * V) * (Y - X) = 2 * (Y - X) by ring] at h11

theorem root_key_valid {b d r x t u : ℕ} (bp : 0 < b)
    (hr : (d : ℤ) * (r : ℤ) ^ 2 = (b : ℤ) * (t : ℤ) + 1)
    (hx : (d : ℤ) * (x : ℤ) ^ 2 = (b : ℤ) * (u : ℤ) + 1) :
    Nat.gcd (Int.gcd (b : ℤ) ((x : ℤ) - (r : ℤ))) (b / Int.gcd (b : ℤ) ((x : ℤ) - (r : ℤ))) ∣ 2 := by
  let g := Int.gcd (b : ℤ) ((x : ℤ) - (r : ℤ))
  have hg_dvd : g ∣ b := by
    have : (g : ℤ) ∣ (b : ℤ) := Int.gcd_dvd_left ..
    exact_mod_cast this
  have hg_pos : 0 < g := Nat.pos_of_dvd_of_pos hg_dvd bp
  let h := b / g
  have hgh : g * h = b := Nat.mul_div_cancel' hg_dvd
  have h1 : (b : ℤ) ∣ (g : ℤ) * ((x : ℤ) + (r : ℤ)) := gcd_times_sum (root_factor hr hx)
  have h2 : (h : ℤ) ∣ (x : ℤ) + (r : ℤ) := by
    obtain ⟨q, hq⟩ := h1
    refine ⟨q, ?_⟩
    have hb : (b : ℤ) = (g : ℤ) * (h : ℤ) := by exact_mod_cast hgh.symm
    have hg0 : (g : ℤ) ≠ 0 := by exact_mod_cast hg_pos.ne'
    apply mul_left_cancel₀ hg0
    linear_combination hq + q * hb
  have h3 : (g : ℤ) ∣ (x : ℤ) - (r : ℤ) := Int.gcd_dvd_right ..
  let k := Nat.gcd g h
  have hkg : (k : ℤ) ∣ (g : ℤ) := by exact_mod_cast Nat.gcd_dvd_left g h
  have hkh : (k : ℤ) ∣ (h : ℤ) := by exact_mod_cast Nat.gcd_dvd_right g h
  have hkx_sub : (k : ℤ) ∣ (x : ℤ) - (r : ℤ) := hkg.trans h3
  have hkx_add : (k : ℤ) ∣ (x : ℤ) + (r : ℤ) := hkh.trans h2
  have hk2x : (k : ℤ) ∣ 2 * (x : ℤ) := by
    have := dvd_add hkx_add hkx_sub
    rwa [show ((x : ℤ) + (r : ℤ)) + ((x : ℤ) - (r : ℤ)) = 2 * (x : ℤ) by ring] at this
  have hk2dx2 : (k : ℤ) ∣ 2 * ((d : ℤ) * (x : ℤ) ^ 2) := by
    obtain ⟨q, hq⟩ := hk2x
    exact ⟨(d : ℤ) * (x : ℤ) * q, by linear_combination (d : ℤ) * (x : ℤ) * hq⟩
  rw [hx] at hk2dx2
  have hkb : (k : ℤ) ∣ (b : ℤ) := hkg.trans (by exact_mod_cast hg_dvd)
  have hk2bu : (k : ℤ) ∣ 2 * ((b : ℤ) * (u : ℤ)) := by
    obtain ⟨q, hq⟩ := hkb
    exact ⟨2 * (u : ℤ) * q, by linear_combination 2 * (u : ℤ) * hq⟩
  have hk2 : (k : ℤ) ∣ 2 := by
    have := dvd_sub hk2dx2 hk2bu
    rwa [show 2 * ((b : ℤ) * (u : ℤ) + 1) - 2 * ((b : ℤ) * (u : ℤ)) = 2 by ring] at this
  change k ∣ 2
  exact_mod_cast hk2

def isQRBool (q d : ℕ) : Bool :=
  if q == 2 then d % 2 == 1
  else d % q != 0 && (d % q) ^ ((q - 1) / 2) % q == 1

lemma isQRBool_of_eq {b d p a q : ℕ} (hq : q.Prime) (hqb : q ∣ b)
    (heq : d * p ^ 2 = b * a + 1) : isQRBool q d = true := by
  have hcop : ¬ q ∣ d := by
    intro hqd
    have h1 : q ∣ d * p ^ 2 := dvd_mul_of_dvd_left hqd _
    rw [heq] at h1
    have h2 : q ∣ b * a := dvd_mul_of_dvd_left hqb _
    exact hq.one_lt.ne' (Nat.dvd_one.mp ((Nat.dvd_add_right h2).mp h1))
  have hcop_p : ¬ q ∣ p := by
    intro hqp
    have h1 : q ∣ d * p ^ 2 := dvd_mul_of_dvd_right (dvd_pow hqp (by decide)) d
    rw [heq] at h1
    have h2 : q ∣ b * a := dvd_mul_of_dvd_left hqb _
    exact hq.one_lt.ne' (Nat.dvd_one.mp ((Nat.dvd_add_right h2).mp h1))
  unfold isQRBool
  by_cases hq2 : q = 2
  · subst hq2
    simp only [beq_self_eq_true, ↓reduceIte, beq_iff_eq]
    have : d % 2 ≠ 0 := fun h => hcop (Nat.dvd_of_mod_eq_zero h)
    omega
  · simp only [beq_iff_eq, hq2, ↓reduceIte, Bool.and_eq_true, bne_iff_ne, ne_eq]
    refine ⟨fun h => hcop (Nat.dvd_of_mod_eq_zero h), ?_⟩
    have : Fact q.Prime := ⟨hq⟩
    have hq_odd : q % 2 = 1 := Nat.odd_iff.mp (hq.odd_of_ne_two hq2)
    have h2e : 2 * ((q - 1) / 2) = q - 1 := by omega
    have hmod : (d : ZMod q) * (p : ZMod q) ^ 2 = 1 := by
      have h1 : ((d * p ^ 2 : ℕ) : ZMod q) = ((b * a + 1 : ℕ) : ZMod q) := by rw [heq]
      push_cast at h1
      have hb0 : (b : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff b q).mpr hqb
      rw [hb0, zero_mul, zero_add] at h1
      exact h1
    have hp0 : (p : ZMod q) ≠ 0 := by
      intro h; exact hcop_p ((ZMod.natCast_eq_zero_iff p q).mp h)
    have hflt : (p : ZMod q) ^ (q - 1) = 1 := ZMod.pow_card_sub_one_eq_one hp0
    have hpow : (d : ZMod q) ^ ((q - 1) / 2) = 1 := by
      have hmul : ((d : ZMod q) * (p : ZMod q) ^ 2) ^ ((q - 1) / 2) = 1 := by rw [hmod, one_pow]
      rw [mul_pow, ← pow_mul, h2e, hflt, mul_one] at hmul
      exact hmul
    have hval : ((d % q) ^ ((q - 1) / 2) % q : ℕ) = ((d : ZMod q) ^ ((q - 1) / 2)).val := by
      rw [← ZMod.val_natCast, Nat.cast_pow, ZMod.natCast_mod]
    rw [hval, hpow]
    exact ZMod.val_one q

def isSqfreeBool (n : ℕ) : Bool :=
  if n == 0 then false
  else
    let rec go (d : ℕ) (fuel : ℕ) : Bool :=
      match fuel with
      | 0 => true
      | f + 1 =>
        if d * d > n then true
        else if n % (d * d) == 0 then false
        else go (d + 1) f
    go 2 n

lemma isSqfreeBool_of_sqfree {n : ℕ} (hn : Squarefree n) : isSqfreeBool n = true := by
  have hn0 : n ≠ 0 := hn.ne_zero
  unfold isSqfreeBool
  simp only [beq_iff_eq, hn0, ↓reduceIte]
  suffices ∀ d fuel, 2 ≤ d → isSqfreeBool.go n d fuel = true by exact this 2 n (by omega)
  intro d fuel
  induction fuel generalizing d with
  | zero => intro _; rfl
  | succ f ih =>
    intro hd
    unfold isSqfreeBool.go
    split_ifs with hgt hdvd
    · rfl
    · exfalso
      simp only [beq_iff_eq] at hdvd
      have hdd : d * d ∣ n := Nat.dvd_of_mod_eq_zero hdvd
      have hu := hn d hdd
      rw [Nat.isUnit_iff] at hu
      omega
    · exact ih (d + 1) (by omega)

lemma prod_ge_of_prime_chain : ∀ (L : List ℕ) (T : Finset ℕ),
    (∀ q ∈ T, q.Prime) →
    L.IsChain (fun x y => ∀ q : ℕ, q.Prime → x < q → y ≤ q) →
    (∀ hL : L ≠ [], ∀ q ∈ T, L.head hL ≤ q) →
    L.length ≤ T.card →
    L.prod ≤ ∏ q ∈ T, q
  | [], T, hT, _, _, _ => by
    simp only [List.prod_nil]
    exact Finset.one_le_prod' fun q hq => (hT q hq).one_lt.le
  | [a], T, hT, _, hhead, hlen => by
    simp only [List.prod_singleton]
    have hne : T.Nonempty := Finset.card_pos.mp (by simp only [List.length_singleton] at hlen; omega)
    obtain ⟨q, hq⟩ := hne
    have hqa : a ≤ q := hhead (by simp) q hq
    calc a ≤ q := hqa
      _ ≤ ∏ x ∈ T, x := Finset.single_le_prod' (fun x hx => (hT x hx).one_lt.le) hq
  | a :: b :: rest, T, hT, hch, hhead, hlen => by
    have hne : T.Nonempty := Finset.card_pos.mp (by simp only [List.length_cons] at hlen; omega)
    let m := T.min' hne
    have hmT : m ∈ T := Finset.min'_mem T hne
    have hma : a ≤ m := hhead (by simp) m hmT
    have ⟨hstep, hch'⟩ := List.isChain_cons_cons.mp hch
    have hhead' : ∀ hL : (b :: rest) ≠ [], ∀ q ∈ T.erase m, (b :: rest).head hL ≤ q := by
      intro _ q hq
      have ⟨hne_m, hqT⟩ := Finset.mem_erase.mp hq
      have hmq : m ≤ q := Finset.min'_le T q hqT
      have hlt : a < q := by omega
      exact hstep q (hT q hqT) hlt
    have hlen' : (b :: rest).length ≤ (T.erase m).card := by
      rw [Finset.card_erase_of_mem hmT]; simp only [List.length_cons] at hlen ⊢; omega
    have ih := prod_ge_of_prime_chain (b :: rest) (T.erase m)
      (fun q hq => hT q (Finset.mem_of_mem_erase hq)) hch' hhead' hlen'
    rw [List.prod_cons, ← Finset.mul_prod_erase T (fun x => x) hmT]
    exact Nat.mul_le_mul hma ih

def maxTailOfList : List ℕ → ℕ → ℕ
  | [], _ => 0
  | p :: ps, rem => if p ≤ rem then 1 + maxTailOfList ps (rem / p) else 0

lemma prod_take_gt_of_maxTail : ∀ (L : List ℕ) (rem : ℕ),
    (∀ x ∈ L, 0 < x) →
    maxTailOfList L rem < L.length →
    rem < (L.take (maxTailOfList L rem + 1)).prod
  | [], _, _, hlen => by simp at hlen
  | p :: ps, rem, hpos, hlen => by
    unfold maxTailOfList at hlen ⊢
    split_ifs with hp
    · simp only [hp, ↓reduceIte, List.length_cons] at hlen
      have hlt : maxTailOfList ps (rem / p) < ps.length := by omega
      have ih := prod_take_gt_of_maxTail ps (rem / p) (fun x hx => hpos x (List.mem_cons_of_mem p hx)) hlt
      have hp0 : 0 < p := hpos p (List.mem_cons_self ..)
      rw [show 1 + maxTailOfList ps (rem / p) + 1 = (maxTailOfList ps (rem / p) + 1) + 1 by omega,
          List.take_succ_cons, List.prod_cons]
      have hdiv : p * (rem / p) + rem % p = rem := Nat.div_add_mod rem p
      have hmod : rem % p < p := Nat.mod_lt rem hp0
      nlinarith
    · simp only [zero_add, List.take_succ_cons, List.take_zero, List.prod_cons, List.prod_nil, mul_one]
      omega

lemma tail_card_le_maxTail (tailList : List ℕ)
    (hpos : ∀ x ∈ tailList, 0 < x)
    (hch : tailList.IsChain (fun x y => ∀ q : ℕ, q.Prime → x < q → y ≤ q))
    {T : Finset ℕ} {rem : ℕ}
    (hT : ∀ q ∈ T, q.Prime)
    (hTge : ∀ hne : tailList ≠ [], ∀ q ∈ T, tailList.head hne ≤ q)
    (hprod : ∏ q ∈ T, q ≤ rem)
    (hrem_lt : rem < tailList.prod) :
    T.card ≤ maxTailOfList tailList rem := by
  have hrem_pos : 1 ≤ rem := le_trans (Finset.one_le_prod' fun q hq => (hT q hq).one_lt.le) hprod
  have hlt_len : maxTailOfList tailList rem < tailList.length := by
    by_contra hge
    push Not at hge
    have hfull : ∀ (L : List ℕ) (r : ℕ), 1 ≤ r → (∀ x ∈ L, 0 < x) → L.length ≤ maxTailOfList L r → L.prod ≤ r := by
      intro L
      induction L with
      | nil => intro r hr _ _; simpa using hr
      | cons p ps ih =>
        intro r _ hps hl
        unfold maxTailOfList at hl
        split_ifs at hl with hp
        · simp only [List.length_cons] at hl
          have hp0 : 0 < p := hps p (List.mem_cons_self ..)
          have hrp : 1 ≤ r / p := Nat.div_pos hp hp0
          have h1 := ih (r / p) hrp (fun x hx => hps x (List.mem_cons_of_mem p hx)) (by omega)
          rw [List.prod_cons]
          calc p * ps.prod ≤ p * (r / p) := Nat.mul_le_mul_left p h1
            _ ≤ r := Nat.mul_div_le r p
        · simp at hl
    have := hfull tailList rem hrem_pos hpos hge
    omega
  by_contra hgt
  push Not at hgt
  let L' := tailList.take (maxTailOfList tailList rem + 1)
  have hL'_len : L'.length = maxTailOfList tailList rem + 1 := List.length_take_of_le (by omega)
  have hL'_ch : L'.IsChain (fun x y => ∀ q : ℕ, q.Prime → x < q → y ≤ q) := hch.take _
  have hL'_head : ∀ hne : L' ≠ [], ∀ q ∈ T, L'.head hne ≤ q := by
    intro hne q hq
    have htl_ne : tailList ≠ [] := by intro h; simp [L', h] at hne
    have heq : L'.head hne = tailList.head htl_ne := by
      cases tailList with
      | nil => exact absurd rfl htl_ne
      | cons p ps => simp [L']
    rw [heq]; exact hTge htl_ne q hq
  have hge := prod_ge_of_prime_chain L' T hT hL'_ch hL'_head (by omega)
  have hlt : rem < L'.prod := prod_take_gt_of_maxTail tailList rem hpos hlt_len
  omega


end OMA.P_Erdos848_R1_H2_R1_H1

end Middle848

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

private theorem coprime_factor_ext {a c a' c' : ℕ}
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

private theorem count_unitary_keys (b : ℕ) (bpos : 0 < b) :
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

private theorem count_unitary_keys_not_four_dvd {b : ℕ} (bpos : 0 < b) (h4 : ¬ 4 ∣ b) :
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

private theorem root_factor {B D R X T U : ℤ}
    (hr : D * R ^ 2 = B * T + 1) (hx : D * X ^ 2 = B * U + 1) : B ∣ (X - R) * (X + R) := by
  refine ⟨R ^ 2 * U - X ^ 2 * T, ?_⟩
  linear_combination R ^ 2 * hx - X ^ 2 * hr

private theorem gcd_times_sum {B R X : ℤ} (hx : B ∣ (X - R) * (X + R)) :
    B ∣ (Int.gcd B (X - R) : ℤ) * (X + R) := by
  obtain ⟨q, hq⟩ := hx
  refine ⟨Int.gcdA B (X - R) * (X + R) + Int.gcdB B (X - R) * q, ?_⟩
  rw [Int.gcd_eq_gcd_ab]
  linear_combination Int.gcdB B (X - R) * hq

private theorem roots_in_class {B D R X Y T U V : ℤ}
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

private theorem root_key_valid {b d r x t u : ℕ} (bp : 0 < b)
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

private def isQRBool (q d : ℕ) : Bool :=
  if q == 2 then d % 2 == 1
  else d % q != 0 && (d % q) ^ ((q - 1) / 2) % q == 1

private lemma isQRBool_of_eq {b d p a q : ℕ} (hq : q.Prime) (hqb : q ∣ b)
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

private def isSqfreeBool (n : ℕ) : Bool :=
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

private lemma isSqfreeBool_of_sqfree {n : ℕ} (hn : Squarefree n) : isSqfreeBool n = true := by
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

private lemma prod_ge_of_prime_chain : ∀ (L : List ℕ) (T : Finset ℕ),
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

private def maxTailOfList : List ℕ → ℕ → ℕ
  | [], _ => 0
  | p :: ps, rem => if p ≤ rem then 1 + maxTailOfList ps (rem / p) else 0

private lemma prod_take_gt_of_maxTail : ∀ (L : List ℕ) (rem : ℕ),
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

private lemma tail_card_le_maxTail (tailList : List ℕ)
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

private def checkQRTree (N_hi : ℕ) (tailList : List ℕ) (w : ℕ → ℕ) (mult bound : ℕ) :
    List ℕ → ℕ → ℕ → List ℕ → Bool
  | [], prod, k_cnt, D =>
    let t := maxTailOfList tailList (N_hi / prod)
    decide (mult * 2 ^ (k_cnt + t) * (D.map w).sum ≤ bound)
  | q :: qs, prod, k_cnt, D =>
    checkQRTree N_hi tailList w mult bound qs prod k_cnt D &&
    (if prod * q < N_hi then
      checkQRTree N_hi tailList w mult bound qs (prod * q) (k_cnt + 1) (D.filter (isQRBool q))
    else true)

private lemma checkQRTree_cons_true (N_hi : ℕ) (tailList : List ℕ) (w : ℕ → ℕ)
    (mult bound q prod k : ℕ) (qs D : List ℕ)
    (left : checkQRTree N_hi tailList w mult bound qs prod k D = true)
    (right : prod * q < N_hi →
      checkQRTree N_hi tailList w mult bound qs (prod*q) (k+1) (D.filter (isQRBool q)) = true) :
    checkQRTree N_hi tailList w mult bound (q::qs) prod k D = true := by
  rw [checkQRTree, left]
  simp only [Bool.true_and]
  split_ifs with h
  · exact right h
  · rfl


private lemma qrTree_sound (N_hi : ℕ) (tailList : List ℕ) (w : ℕ → ℕ) (mult bound : ℕ)
    (b : ℕ) (hb_pos : 0 < b) (hb_le : b ≤ N_hi) (hN_ne : b = N_hi → 25 ∣ b)
    (qs : List ℕ) (prod k_cnt : ℕ) (D : List ℕ)
    (hqs_pr : ∀ q ∈ qs, q.Prime) (hqs_nd : qs.Nodup)
    (hprod_dvd : prod ∣ b) (hprod_pos : 0 < prod) (hprod_no25 : ¬ 25 ∣ prod)
    (hdisj : ∀ q ∈ qs, ¬ q ∣ prod)
    (hcheck : checkQRTree N_hi tailList w mult bound qs prod k_cnt D = true) :
    let S := (qs.filter (fun q => decide (q ∣ b))).toFinset
    let D' := D.filter (fun d => qs.all (fun q => !(decide (q ∣ b)) || isQRBool q d))
    let t := maxTailOfList tailList (N_hi / (prod * ∏ q ∈ S, q))
    mult * 2 ^ (k_cnt + S.card + t) * (D'.map w).sum ≤ bound := by
  induction qs generalizing prod k_cnt D with
  | nil =>
    simp only [checkQRTree, decide_eq_true_eq] at hcheck
    simpa [List.filter_nil, Finset.prod_empty, mul_one] using hcheck
  | cons q qs ih =>
    simp only [checkQRTree, Bool.and_eq_true] at hcheck
    have hq_pr : q.Prime := hqs_pr q (List.mem_cons_self ..)
    have hqs_pr' : ∀ r ∈ qs, r.Prime := fun r hr => hqs_pr r (List.mem_cons_of_mem q hr)
    have ⟨hq_not_mem, hqs_nd'⟩ := List.nodup_cons.mp hqs_nd
    have hdisj' : ∀ r ∈ qs, ¬ r ∣ prod := fun r hr => hdisj r (List.mem_cons_of_mem q hr)
    by_cases hqb : q ∣ b
    · have hcop : Nat.Coprime prod q := (Nat.Prime.coprime_iff_not_dvd hq_pr).mpr (hdisj q (List.mem_cons_self ..)) |>.symm
      have hprodq_dvd : prod * q ∣ b := hcop.mul_dvd_of_dvd_of_dvd hprod_dvd hqb
      have hprodq_no25 : ¬ 25 ∣ prod * q := by
        intro h25
        by_cases hq5 : q = 5
        · subst hq5
          have h5p : 5 ∣ prod := by
            have : 5 * 5 ∣ prod * 5 := h25
            exact (Nat.mul_dvd_mul_iff_right (by decide)).mp this
          exact hdisj 5 (List.mem_cons_self ..) h5p
        · have hcop25 : Nat.Coprime 25 q := by
            rw [show (25 : ℕ) = 5 ^ 2 by decide]
            exact (Nat.prime_five.coprime_iff_not_dvd.mpr fun h => by
              rcases hq_pr.eq_one_or_self_of_dvd 5 h with h1 | h5 <;> omega).pow_left 2
          exact hprod_no25 (hcop25.dvd_of_dvd_mul_right h25)
      have hprodq_lt : prod * q < N_hi := by
        have hle := Nat.le_of_dvd hb_pos hprodq_dvd
        by_cases hbeq : b = N_hi
        · have hne : prod * q ≠ b := fun heq => hprodq_no25 (heq ▸ hN_ne hbeq)
          omega
        · omega
      have hcheck2 : checkQRTree N_hi tailList w mult bound qs (prod * q) (k_cnt + 1) (D.filter (isQRBool q)) = true := by
        simpa [hprodq_lt] using hcheck.2
      have hdisj_q : ∀ r ∈ qs, ¬ r ∣ prod * q := by
        intro r hr hdvd
        rcases (hqs_pr' r hr).dvd_mul.mp hdvd with h1 | h2
        · exact hdisj' r hr h1
        · rcases hq_pr.eq_one_or_self_of_dvd r h2 with h1 | hself
          · exact (hqs_pr' r hr).ne_one h1
          · exact hq_not_mem (hself ▸ hr)
      have hrec := ih (prod * q) (k_cnt + 1) (D.filter (isQRBool q)) hqs_pr' hqs_nd' hprodq_dvd
        (Nat.mul_pos hprod_pos hq_pr.pos) hprodq_no25 hdisj_q hcheck2
      dsimp only at hrec ⊢
      have hS_eq : ((q :: qs).filter (fun r => decide (r ∣ b))).toFinset =
          insert q (qs.filter (fun r => decide (r ∣ b))).toFinset := by
        ext r; simp [hqb]
      have hq_not_in : q ∉ (qs.filter (fun r => decide (r ∣ b))).toFinset := by
        simp [hq_not_mem]
      have hcard_eq : k_cnt + ((q :: qs).filter (fun r => decide (r ∣ b))).toFinset.card =
          (k_cnt + 1) + (qs.filter (fun r => decide (r ∣ b))).toFinset.card := by
        rw [hS_eq, Finset.card_insert_of_notMem hq_not_in]; omega
      have hprod_eq : prod * ∏ r ∈ ((q :: qs).filter (fun r => decide (r ∣ b))).toFinset, r =
          (prod * q) * ∏ r ∈ (qs.filter (fun r => decide (r ∣ b))).toFinset, r := by
        rw [hS_eq, Finset.prod_insert hq_not_in]; ring
      have hD_eq : D.filter (fun d => (q :: qs).all (fun r => !(decide (r ∣ b)) || isQRBool r d)) =
          (D.filter (isQRBool q)).filter (fun d => qs.all (fun r => !(decide (r ∣ b)) || isQRBool r d)) := by
        rw [List.filter_filter]
        apply List.filter_congr
        intro d _
        simp [hqb, Bool.and_comm]
      rw [hcard_eq, hprod_eq, hD_eq]
      exact hrec
    · have hrec := ih prod k_cnt D hqs_pr' hqs_nd' hprod_dvd hprod_pos hprod_no25 hdisj' hcheck.1
      dsimp only at hrec ⊢
      have hS_eq : ((q :: qs).filter (fun r => decide (r ∣ b))).toFinset =
          (qs.filter (fun r => decide (r ∣ b))).toFinset := by
        ext r; simp [hqb]
      have hD_eq : D.filter (fun d => (q :: qs).all (fun r => !(decide (r ∣ b)) || isQRBool r d)) =
          D.filter (fun d => qs.all (fun r => !(decide (r ∣ b)) || isQRBool r d)) := by
        apply List.filter_congr
        intro d _
        simp [hqb]
      rw [hS_eq, hD_eq]
      exact hrec

private def D_mod25_40 : List ℕ :=
  (List.range 1601).filter (fun d => 1 ≤ d && (d % 5 == 2 || d % 5 == 3) && isSqfreeBool d)

private def D_mod25_48 : List ℕ :=
  (List.range 2305).filter (fun d => 1 ≤ d && (d % 5 == 2 || d % 5 == 3) && isSqfreeBool d)

private def D_sqf_40 : List ℕ :=
  (List.range 1601).filter (fun d => 1 ≤ d && isSqfreeBool d)

private def D_sqf_48 : List ℕ :=
  (List.range 2305).filter (fun d => 1 ≤ d && isSqfreeBool d)

set_option maxHeartbeats 0 in
private lemma cert_ib_cop_10M :
    checkQRTree 10000000 [53, 59, 61, 67] (fun _ => 1) 2 6528
      [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47] 1 0 D_mod25_40 = true := by
  apply checkQRTree_cons_true <;>
    (try intro h) <;>
    apply checkQRTree_cons_true <;>
    (try intro h) <;>
    apply checkQRTree_cons_true <;>
    (try intro h) <;>
    decide +kernel

set_option maxHeartbeats 0 in
private lemma cert_ib_cop_40M :
    checkQRTree 40000000 [37, 41, 43, 47, 53] (fun _ => 1) 2 13024
      [7, 11, 13, 17, 19, 23, 29, 31] 1 0 D_mod25_40 = true := by
  apply checkQRTree_cons_true <;>
    (try intro h) <;>
    apply checkQRTree_cons_true <;>
    (try intro h) <;>
    apply checkQRTree_cons_true <;>
    (try intro h) <;>
    decide +kernel

set_option maxHeartbeats 0 in
private lemma cert_ib_cop_160M :
    checkQRTree 160000000 [29, 31, 37, 41, 43, 47] (fun _ => 1) 2 37440
      [7, 11, 13, 17, 19, 23] 1 0 D_mod25_48 = true := by
  apply checkQRTree_cons_true <;>
    (try intro h) <;>
    apply checkQRTree_cons_true <;>
    (try intro h) <;>
    apply checkQRTree_cons_true <;>
    (try intro h) <;>
    decide +kernel

set_option maxHeartbeats 0 in
private lemma cert_ib_even2_10M :
    checkQRTree 10000000 [53, 59, 61, 67] (fun _ => 1) 4 8672
      [3, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47] 2 0 (D_mod25_40.filter (fun d => d % 2 == 1)) = true := by
  apply checkQRTree_cons_true <;>
    (try intro h) <;>
    apply checkQRTree_cons_true <;>
    (try intro h) <;>
    apply checkQRTree_cons_true <;>
    (try intro h) <;>
    decide +kernel

set_option maxHeartbeats 0 in
private lemma cert_ib_even4_10M :
    checkQRTree 10000000 [53, 59, 61, 67] (fun _ => 1) 8 8896
      [3, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47] 4 0 (D_mod25_40.filter (fun d => d % 4 == 1)) = true := by
  apply checkQRTree_cons_true <;>
    (try intro h) <;>
    apply checkQRTree_cons_true <;>
    (try intro h) <;>
    apply checkQRTree_cons_true <;>
    (try intro h) <;>
    decide +kernel

set_option maxHeartbeats 0 in
private lemma cert_ib_even2_40M :
    checkQRTree 40000000 [37, 41, 43, 47, 53] (fun _ => 1) 4 17344
      [3, 7, 11, 13, 17, 19, 23, 29, 31] 2 0 (D_mod25_40.filter (fun d => d % 2 == 1)) = true := by
  apply checkQRTree_cons_true <;>
    (try intro h) <;>
    apply checkQRTree_cons_true <;>
    (try intro h) <;>
    apply checkQRTree_cons_true <;>
    (try intro h) <;>
    decide +kernel

set_option maxHeartbeats 0 in
private lemma cert_ib_even4_40M :
    checkQRTree 40000000 [37, 41, 43, 47, 53] (fun _ => 1) 8 17792
      [3, 7, 11, 13, 17, 19, 23, 29, 31] 4 0 (D_mod25_40.filter (fun d => d % 4 == 1)) = true := by
  apply checkQRTree_cons_true <;>
    (try intro h) <;>
    apply checkQRTree_cons_true <;>
    (try intro h) <;>
    apply checkQRTree_cons_true <;>
    (try intro h) <;>
    decide +kernel

set_option maxHeartbeats 0 in
private lemma cert_ib_even2_160M :
    checkQRTree 160000000 [29, 31, 37, 41, 43, 47] (fun _ => 1) 4 49920
      [3, 7, 11, 13, 17, 19, 23] 2 0 (D_mod25_48.filter (fun d => d % 2 == 1)) = true := by
  apply checkQRTree_cons_true <;>
    (try intro h) <;>
    apply checkQRTree_cons_true <;>
    (try intro h) <;>
    apply checkQRTree_cons_true <;>
    (try intro h) <;>
    decide +kernel

set_option maxHeartbeats 0 in
private lemma cert_ib_even4_160M :
    checkQRTree 160000000 [29, 31, 37, 41, 43, 47] (fun _ => 1) 8 25344
      [3, 7, 11, 13, 17, 19, 23] 4 0 (D_mod25_48.filter (fun d => d % 4 == 1)) = true := by
  apply checkQRTree_cons_true <;>
    (try intro h) <;>
    apply checkQRTree_cons_true <;>
    (try intro h) <;>
    apply checkQRTree_cons_true <;>
    (try intro h) <;>
    decide +kernel

set_option maxHeartbeats 0 in
private lemma cert_ib_div3_10M :
    checkQRTree 10000000 [53, 59, 61, 67] (fun _ => 1) 4 4928
      [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47] 3 0 (D_mod25_40.filter (fun d => d % 3 == 1)) = true := by
  apply checkQRTree_cons_true <;>
    (try intro h) <;>
    apply checkQRTree_cons_true <;>
    (try intro h) <;>
    apply checkQRTree_cons_true <;>
    (try intro h) <;>
    decide +kernel

set_option maxHeartbeats 0 in
private lemma cert_ib_div3_40M :
    checkQRTree 40000000 [37, 41, 43, 47, 53] (fun _ => 1) 4 10112
      [7, 11, 13, 17, 19, 23, 29, 31] 3 0 (D_mod25_40.filter (fun d => d % 3 == 1)) = true := by
  apply checkQRTree_cons_true <;>
    (try intro h) <;>
    apply checkQRTree_cons_true <;>
    (try intro h) <;>
    apply checkQRTree_cons_true <;>
    (try intro h) <;>
    decide +kernel

set_option maxHeartbeats 0 in
private lemma cert_ib_div3_160M :
    checkQRTree 160000000 [29, 31, 37, 41, 43, 47] (fun _ => 1) 4 28288
      [7, 11, 13, 17, 19, 23] 3 0 (D_mod25_48.filter (fun d => d % 3 == 1)) = true := by
  apply checkQRTree_cons_true <;>
    (try intro h) <;>
    apply checkQRTree_cons_true <;>
    (try intro h) <;>
    apply checkQRTree_cons_true <;>
    (try intro h) <;>
    decide +kernel

set_option maxHeartbeats 0 in
private lemma cert_gen_odd_10M :
    checkQRTree 10000000 [53, 59, 61, 67] (fun d => 1 + 40 / (2 * d)) 1 8240
      [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47] 1 0 D_sqf_40 = true := by
  apply checkQRTree_cons_true <;>
    (try intro h) <;>
    apply checkQRTree_cons_true <;>
    (try intro h) <;>
    apply checkQRTree_cons_true <;>
    (try intro h) <;>
    decide +kernel

set_option maxHeartbeats 0 in
private lemma cert_gen_odd_40M :
    checkQRTree 40000000 [37, 41, 43, 47, 53] (fun d => 1 + 40 / (2 * d)) 1 16480
      [3, 5, 7, 11, 13, 17, 19, 23, 29, 31] 1 0 D_sqf_40 = true := by
  apply checkQRTree_cons_true <;>
    (try intro h) <;>
    apply checkQRTree_cons_true <;>
    (try intro h) <;>
    apply checkQRTree_cons_true <;>
    (try intro h) <;>
    decide +kernel

set_option maxHeartbeats 0 in
private lemma cert_gen_odd_160M :
    checkQRTree 160000000 [29, 31, 37, 41, 43, 47] (fun d => 1 + 48 / (2 * d)) 1 46944
      [3, 5, 7, 11, 13, 17, 19, 23] 1 0 D_sqf_48 = true := by
  apply checkQRTree_cons_true <;>
    (try intro h) <;>
    apply checkQRTree_cons_true <;>
    (try intro h) <;>
    apply checkQRTree_cons_true <;>
    (try intro h) <;>
    decide +kernel

set_option maxHeartbeats 0 in
private lemma cert_gen_even2_10M :
    checkQRTree 10000000 [53, 59, 61, 67] (fun d => 1 + 40 / d) 2 11840
      [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47] 2 0 (D_sqf_40.filter (fun d => d % 2 == 1)) = true := by
  apply checkQRTree_cons_true <;>
    (try intro h) <;>
    apply checkQRTree_cons_true <;>
    (try intro h) <;>
    apply checkQRTree_cons_true <;>
    (try intro h) <;>
    decide +kernel

set_option maxHeartbeats 0 in
private lemma cert_gen_even4_10M :
    checkQRTree 10000000 [53, 59, 61, 67] (fun d => 1 + 40 / d) 4 12416
      [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47] 4 0 (D_sqf_40.filter (fun d => d % 4 == 1)) = true := by
  apply checkQRTree_cons_true <;>
    (try intro h) <;>
    apply checkQRTree_cons_true <;>
    (try intro h) <;>
    apply checkQRTree_cons_true <;>
    (try intro h) <;>
    decide +kernel

set_option maxHeartbeats 0 in
private lemma cert_gen_even2_40M :
    checkQRTree 40000000 [37, 41, 43, 47, 53] (fun d => 1 + 40 / d) 2 23552
      [3, 5, 7, 11, 13, 17, 19, 23, 29, 31] 2 0 (D_sqf_40.filter (fun d => d % 2 == 1)) = true := by
  apply checkQRTree_cons_true <;>
    (try intro h) <;>
    apply checkQRTree_cons_true <;>
    (try intro h) <;>
    apply checkQRTree_cons_true <;>
    (try intro h) <;>
    decide +kernel

set_option maxHeartbeats 0 in
private lemma cert_gen_even4_40M :
    checkQRTree 40000000 [37, 41, 43, 47, 53] (fun d => 1 + 40 / d) 4 24320
      [3, 5, 7, 11, 13, 17, 19, 23, 29, 31] 4 0 (D_sqf_40.filter (fun d => d % 4 == 1)) = true := by
  apply checkQRTree_cons_true <;>
    (try intro h) <;>
    apply checkQRTree_cons_true <;>
    (try intro h) <;>
    apply checkQRTree_cons_true <;>
    (try intro h) <;>
    decide +kernel

set_option maxHeartbeats 0 in
private lemma cert_gen_even2_160M :
    checkQRTree 160000000 [29, 31, 37, 41, 43, 47] (fun d => 1 + 48 / d) 2 66496
      [3, 5, 7, 11, 13, 17, 19, 23] 2 0 (D_sqf_48.filter (fun d => d % 2 == 1)) = true := by
  apply checkQRTree_cons_true <;>
    (try intro h) <;>
    apply checkQRTree_cons_true <;>
    (try intro h) <;>
    apply checkQRTree_cons_true <;>
    (try intro h) <;>
    decide +kernel

set_option maxHeartbeats 0 in
private lemma cert_gen_even4_160M :
    checkQRTree 160000000 [29, 31, 37, 41, 43, 47] (fun d => 1 + 48 / d) 4 35200
      [3, 5, 7, 11, 13, 17, 19, 23] 4 0 (D_sqf_48.filter (fun d => d % 4 == 1)) = true := by
  apply checkQRTree_cons_true <;>
    (try intro h) <;>
    apply checkQRTree_cons_true <;>
    (try intro h) <;>
    apply checkQRTree_cons_true <;>
    (try intro h) <;>
    decide +kernel

private lemma mod25_div_rem {d p : ℕ} (h : (d * p ^ 2) % 25 = 2) : d % 5 = 2 ∨ d % 5 = 3 := by
  have h1 : (d * p ^ 2) % 5 = 2 := by omega
  have h5 : ((d % 5) * (p % 5) ^ 2) % 5 = 2 := by
    have hz : ((d % 5) * (p % 5) ^ 2) % 5 = (d * p ^ 2) % 5 := by
      rw [Nat.mul_mod d, Nat.pow_mod p]; simp [Nat.mul_mod]
    exact hz.trans h1
  have hfin : ∀ a x : Fin 5, (a.val * x.val ^ 2) % 5 = 2 → a.val = 2 ∨ a.val = 3 := by decide
  exact hfin ⟨d % 5, Nat.mod_lt _ (by decide)⟩ ⟨p % 5, Nat.mod_lt _ (by decide)⟩ h5

private lemma root_tag_mod25 {d p q : ℕ} (hp : (d * p ^ 2) % 25 = 2) (hq : (d * q ^ 2) % 25 = 2)
    (htag : (p % 25 ≤ 12) = (q % 25 ≤ 12)) : p ≡ q [MOD 25] := by
  have hfin : ∀ a x y : Fin 25, (a.val * x.val ^ 2) % 25 = 2 → (a.val * y.val ^ 2) % 25 = 2 →
      (x.val ≤ 12) = (y.val ≤ 12) → x = y := by decide +kernel
  have hr (z : ℕ) : ((d % 25) * (z % 25) ^ 2) % 25 = (d * z ^ 2) % 25 := by
    rw [Nat.mul_mod d, Nat.pow_mod z]; simp [Nat.mul_mod]
  have hEq := hfin ⟨d % 25, Nat.mod_lt _ (by decide)⟩ ⟨p % 25, Nat.mod_lt _ (by decide)⟩
    ⟨q % 25, Nat.mod_lt _ (by decide)⟩ ((hr p).trans hp) ((hr q).trans hq) htag
  exact congrArg Fin.val hEq

private lemma fibre_spacing_mod25 {b N K d x y p q : ℕ} (bp : 0 < b) (hK : K ≤ 48) (hd : 2 ≤ d)
    (hy : y ≤ N) (ex : d * p ^ 2 = b * x + 1) (ey : d * q ^ 2 = b * y + 1)
    (big : N < K * p) (hlt : p < q) (hm : 2 * p ≡ 2 * q [MOD 25 * b]) : False := by
  have hgap : 2 * p + 25 * b ≤ 2 * q := hm.add_le_of_lt (by omega)
  let t := q - p
  have hq_eq : q = p + t := by omega
  have ht : 25 * b ≤ 2 * t := by omega
  have hmul : 25 * b * p ≤ 2 * p * t := by nlinarith
  have hNbp : b * N < 48 * b * p := by
    have h1 : b * N < b * (K * p) := Nat.mul_lt_mul_of_pos_left big bp
    have h2 : K * p ≤ 48 * p := Nat.mul_le_mul_right p hK
    nlinarith
  have hbt : b * N < d * (2 * p * t) := by nlinarith
  have he : b * y = b * x + d * (2 * p * t + t ^ 2) := by
    rw [hq_eq] at ey; nlinarith
  have hby : b * y ≤ b * N := Nat.mul_le_mul_left b hy
  nlinarith

private lemma fibre_card_le_general {N K b d step w : ℕ} (hN : 0 < N) (hb : 0 < b) (hd : 0 < d)
    (hstep : 0 < step) (hw : K * b ≤ 2 * d * step * (1 + w))
    (T : Finset ℕ) (p : ℕ → ℕ)
    (hdom : ∀ a ∈ T, a ≤ N)
    (heq : ∀ a ∈ T, d * (p a) ^ 2 = b * a + 1)
    (hbig : ∀ a ∈ T, N < K * p a)
    (hstep_dvd : ∀ x ∈ T, ∀ y ∈ T, p x ≤ p y → step ∣ p y - p x) :
    T.card ≤ 1 + w := by
  by_cases hne : T.Nonempty
  · set pmin := (T.image p).min' (hne.image p)
    obtain ⟨a₀, ha₀T, hp₀⟩ := Finset.mem_image.mp (Finset.min'_mem (T.image p) (hne.image p))
    change p a₀ = pmin at hp₀
    have hmin_le : ∀ a ∈ T, pmin ≤ p a := fun a ha => Finset.min'_le _ _ (Finset.mem_image_of_mem p ha)
    let idx (a : ℕ) : ℕ := (p a - pmin) / step
    have hinj : Set.InjOn idx (T : Set ℕ) := by
      intro x hx y hy hidx
      dsimp only [idx] at hidx
      have h1 : step ∣ p x - pmin := by rw [← hp₀]; exact hstep_dvd a₀ ha₀T x hx (by rw [hp₀]; exact hmin_le x hx)
      have h2 : step ∣ p y - pmin := by rw [← hp₀]; exact hstep_dvd a₀ ha₀T y hy (by rw [hp₀]; exact hmin_le y hy)
      have hpx_sub : p x - pmin = step * ((p x - pmin) / step) := (Nat.mul_div_cancel' h1).symm
      have hpy_sub : p y - pmin = step * ((p y - pmin) / step) := (Nat.mul_div_cancel' h2).symm
      rw [hidx] at hpx_sub
      have hpx_ge := hmin_le x hx
      have hpy_ge := hmin_le y hy
      have hpeq : p x = p y := by omega
      have hx_eq := heq x hx
      have hy_eq := heq y hy
      rw [hpeq] at hx_eq
      have : b * x = b * y := by omega
      exact Nat.eq_of_mul_eq_mul_left hb this
    have hmaps : Set.MapsTo idx (T : Set ℕ) ((Finset.range (1 + w)) : Set ℕ) := by
      intro a ha
      rw [Finset.mem_coe, Finset.mem_range]
      dsimp only [idx]
      have hge : pmin ≤ p a := hmin_le a ha
      have ha_eq := heq a ha
      have h0_eq := heq a₀ ha₀T
      rw [hp₀] at h0_eq
      have hdiff : d * ((p a - pmin) * (p a + pmin)) = b * (a - a₀) := by
        have hba : a₀ ≤ a := by
          have : pmin ^ 2 ≤ (p a) ^ 2 := Nat.pow_le_pow_left hge 2
          nlinarith
        zify [hge, hba]
        have haZ : (d : ℤ) * (p a : ℤ) ^ 2 = (b : ℤ) * (a : ℤ) + 1 := by exact_mod_cast ha_eq
        have h0Z : (d : ℤ) * (pmin : ℤ) ^ 2 = (b : ℤ) * (a₀ : ℤ) + 1 := by exact_mod_cast h0_eq
        linear_combination haZ - h0Z
      have hsum_big : 2 * N < K * (p a + pmin) := by
        have h1 := hbig a ha
        have h2 := hbig a₀ ha₀T
        rw [hp₀] at h2
        rw [mul_add]; omega
      have hba_lt : a - a₀ ≤ N := le_trans (Nat.sub_le a a₀) (hdom a ha)
      by_cases hpa_eq : p a = pmin
      · rw [hpa_eq, Nat.sub_self, Nat.zero_div]; omega
      · have hsub_pos : 0 < p a - pmin := by omega
        have hmul1 : 2 * d * (p a - pmin) * N < K * (d * ((p a - pmin) * (p a + pmin))) := by
          have := Nat.mul_lt_mul_of_pos_left hsum_big (Nat.mul_pos hd hsub_pos)
          linarith
        rw [hdiff] at hmul1
        have hmul2 : K * (b * (a - a₀)) ≤ K * b * N := by
          have := Nat.mul_le_mul_left (K * b) hba_lt
          linarith
        have hlt_N : 2 * d * (p a - pmin) * N < K * b * N := lt_of_lt_of_le hmul1 hmul2
        have hlt : 2 * d * (p a - pmin) < K * b := Nat.lt_of_mul_lt_mul_right hlt_N
        have hlt_step : 2 * d * (p a - pmin) < 2 * d * (step * (1 + w)) := by nlinarith
        have hlt_s : p a - pmin < step * (1 + w) := Nat.lt_of_mul_lt_mul_left hlt_step
        exact (Nat.div_lt_iff_lt_mul hstep).mpr (by rw [mul_comm]; exact hlt_s)
    simpa using Finset.card_le_card_of_injOn idx hmaps hinj
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp

private lemma div_sqfree_and_bound {N K b a p : ℕ} (hN : K * K ≤ N) (ha : a ≤ N) (hb : b ≤ N)
    (hbig : N < K * p) (hdvd : p * p ∣ b * a + 1)
    (hno_small : ∀ q : ℕ, q.Prime → K * q ≤ N → ¬ q * q ∣ b * a + 1) :
    let d := (b * a + 1) / (p * p)
    1 ≤ d ∧ d ≤ K * K ∧ Squarefree d ∧ d * p ^ 2 = b * a + 1 := by
  dsimp only
  set d := (b * a + 1) / (p * p)
  have heq : d * p ^ 2 = b * a + 1 := by
    rw [pow_two]; exact Nat.div_mul_cancel hdvd
  have hd1 : 1 ≤ d := by
    rcases Nat.eq_zero_or_pos d with hd0 | hdpos
    · rw [hd0, zero_mul] at heq; omega
    · exact hdpos
  have hd_le : d ≤ K * K := by
    have h1 : b * a + 1 ≤ N * N + 1 := by nlinarith
    have h2 : (N + 1) * (N + 1) ≤ (K * p) * (K * p) := Nat.mul_le_mul hbig hbig
    have h3 : d * (p * p) < (K * K) * (p * p) := by
      have : b * a + 1 < (N + 1) * (N + 1) := by nlinarith
      nlinarith [show d * (p * p) = b * a + 1 by rw [← pow_two]; exact heq]
    exact (Nat.lt_of_mul_lt_mul_right h3).le
  have hsqf : Squarefree d := by
    rw [Nat.squarefree_iff_prime_squarefree]
    intro q hq hqq
    have hq_le : q * q ≤ d := Nat.le_of_dvd (by omega) hqq
    have hq_le_K : q ≤ K := by nlinarith
    have hKq : K * q ≤ N := le_trans (Nat.mul_le_mul_left K hq_le_K) hN
    have hq_dvd_ba : q * q ∣ b * a + 1 := by
      rw [← heq]; exact dvd_mul_of_dvd_left hqq _
    exact hno_small q hq hKq hq_dvd_ba
  exact ⟨hd1, hd_le, hsqf, heq⟩

private lemma div_mod4_eq_one_of_four_dvd {b a d p : ℕ} (h4 : 4 ∣ b) (hp : p.Prime) (hp2 : 2 < p)
    (heq : d * p ^ 2 = b * a + 1) : d % 4 = 1 := by
  have hp_odd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have hp2_mod4 : p ^ 2 % 4 = 1 := by
    have : p = 2 * (p / 2) + 1 := by omega
    rw [this]; ring_nf; omega
  have hba_mod4 : (b * a + 1) % 4 = 1 := by
    obtain ⟨k, rfl⟩ := h4
    rw [show 4 * k * a + 1 = 1 + 4 * (k * a) by ring]; omega
  have h1 : ((d % 4) * (p ^ 2 % 4)) % 4 = 1 := by
    rw [← Nat.mul_mod, heq, hba_mod4]
  rw [hp2_mod4, mul_one, Nat.mod_mod] at h1
  exact h1

private lemma prime_chain_53 :
    ([53, 59, 61, 67] : List ℕ).IsChain (fun x y => ∀ q : ℕ, q.Prime → x < q → y ≤ q) := by
  have h1 : ∀ q : ℕ, q.Prime → 53 < q → 59 ≤ q := fun q hq hgt => by
    by_contra hlt; push Not at hlt; have : q ≤ 58 := by omega
    interval_cases q <;> exact absurd hq (by decide)
  have h2 : ∀ q : ℕ, q.Prime → 59 < q → 61 ≤ q := fun q hq hgt => by
    by_contra hlt; push Not at hlt; have : q ≤ 60 := by omega
    interval_cases q <;> exact absurd hq (by decide)
  have h3 : ∀ q : ℕ, q.Prime → 61 < q → 67 ≤ q := fun q hq hgt => by
    by_contra hlt; push Not at hlt; have : q ≤ 66 := by omega
    interval_cases q <;> exact absurd hq (by decide)
  simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
  exact ⟨h1, h2, h3⟩

private lemma prime_chain_37 :
    ([37, 41, 43, 47, 53] : List ℕ).IsChain (fun x y => ∀ q : ℕ, q.Prime → x < q → y ≤ q) := by
  have h1 : ∀ q : ℕ, q.Prime → 37 < q → 41 ≤ q := fun q hq hgt => by
    by_contra hlt; push Not at hlt; have : q ≤ 40 := by omega
    interval_cases q <;> exact absurd hq (by decide)
  have h2 : ∀ q : ℕ, q.Prime → 41 < q → 43 ≤ q := fun q hq hgt => by
    by_contra hlt; push Not at hlt; have : q ≤ 42 := by omega
    interval_cases q <;> exact absurd hq (by decide)
  have h3 : ∀ q : ℕ, q.Prime → 43 < q → 47 ≤ q := fun q hq hgt => by
    by_contra hlt; push Not at hlt; have : q ≤ 46 := by omega
    interval_cases q <;> exact absurd hq (by decide)
  have h4 : ∀ q : ℕ, q.Prime → 47 < q → 53 ≤ q := fun q hq hgt => by
    by_contra hlt; push Not at hlt; have : q ≤ 52 := by omega
    interval_cases q <;> exact absurd hq (by decide)
  simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
  exact ⟨h1, h2, h3, h4⟩

private lemma prime_chain_29 :
    ([29, 31, 37, 41, 43, 47] : List ℕ).IsChain (fun x y => ∀ q : ℕ, q.Prime → x < q → y ≤ q) := by
  have h1 : ∀ q : ℕ, q.Prime → 29 < q → 31 ≤ q := fun q hq hgt => by
    by_contra hlt; push Not at hlt; have : q ≤ 30 := by omega
    interval_cases q <;> exact absurd hq (by decide)
  have h2 : ∀ q : ℕ, q.Prime → 31 < q → 37 ≤ q := fun q hq hgt => by
    by_contra hlt; push Not at hlt; have : q ≤ 36 := by omega
    interval_cases q <;> exact absurd hq (by decide)
  have h3 : ∀ q : ℕ, q.Prime → 37 < q → 41 ≤ q := fun q hq hgt => by
    by_contra hlt; push Not at hlt; have : q ≤ 40 := by omega
    interval_cases q <;> exact absurd hq (by decide)
  have h4 : ∀ q : ℕ, q.Prime → 41 < q → 43 ≤ q := fun q hq hgt => by
    by_contra hlt; push Not at hlt; have : q ≤ 42 := by omega
    interval_cases q <;> exact absurd hq (by decide)
  have h5 : ∀ q : ℕ, q.Prime → 43 < q → 47 ≤ q := fun q hq hgt => by
    by_contra hlt; push Not at hlt; have : q ≤ 46 := by omega
    interval_cases q <;> exact absurd hq (by decide)
  simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
  exact ⟨h1, h2, h3, h4, h5⟩

open scoped Classical

private lemma large_prime_qr_master
    {N K b N_hi prod0 mult_base key_extra bound : ℕ}
    (qs tailList D0 : List ℕ) (w : ℕ → ℕ)
    (hNlo : K * K ≤ N) (hN_hi : N ≤ N_hi) (hN_ne : b = N_hi → 25 ∣ b) (hb : b ∈ Icc 1 N)
    (hqs_pr : ∀ q ∈ qs, q.Prime) (hqs_nd : qs.Nodup)
    (hprod0_dvd : prod0 ∣ b) (hprod0_pos : 0 < prod0) (hprod0_no25 : ¬ 25 ∣ prod0) (hdisj : ∀ q ∈ qs, ¬ q ∣ prod0)
    (htail_pos : ∀ x ∈ tailList, 0 < x)
    (htail_ch : tailList.IsChain (fun x y => ∀ q : ℕ, q.Prime → x < q → y ≤ q))
    (htail_cover : ∀ q : ℕ, q.Prime → q ∣ b → ¬ q ∣ prod0 → q ∉ qs → ∀ hne : tailList ≠ [], tailList.head hne ≤ q)
    (htail_prod : N_hi < tailList.prod)
    (hD0_nd : D0.Nodup)
    (hmult : (if 4 ∣ b then 2 else 1) * key_extra * 2 ^ prod0.primeFactors.card ≤ mult_base)
    (hcheck : checkQRTree N_hi tailList w mult_base bound qs prod0 0 D0 = true)
    (S : Finset ℕ)
    (hS : ∀ a ∈ S, a ∈ Icc 1 N ∧ (∃ p, p.Prime ∧ N < K * p ∧ p * p ∣ b * a + 1) ∧
      (∀ q, q.Prime → K * q ≤ N → ¬ q * q ∣ b * a + 1))
    (hD_mem : ∀ a ∈ S, ∀ p : ℕ, p.Prime → N < K * p → p * p ∣ b * a + 1 →
      (b * a + 1) / (p * p) ∈ D0)
    (hfibre : ∀ d ∈ D0, ∀ (T : Finset ℕ) (p : ℕ → ℕ),
      (∀ a ∈ T, a ∈ S ∧ d * (p a) ^ 2 = b * a + 1 ∧ N < K * p a) →
      (∀ x ∈ T, ∀ y ∈ T, (b : ℤ) ∣ 2 * ((p y : ℤ) - (p x : ℤ))) →
      T.card ≤ key_extra * w d) :
    S.card ≤ bound := by
  have hb_pos : 0 < b := (Finset.mem_Icc.mp hb).1
  have hb_le : b ≤ N := (Finset.mem_Icc.mp hb).2
  have hb_le_hi : b ≤ N_hi := le_trans hb_le hN_hi
  let pOf (a : ℕ) : ℕ := if h : a ∈ S then Classical.choose (hS a h).2.1 else 0
  let dOf (a : ℕ) : ℕ := (b * a + 1) / (pOf a * pOf a)
  let D' := D0.filter (fun d => qs.all (fun q => !(decide (q ∣ b)) || isQRBool q d))
  have hd_in_D' : ∀ a ∈ S, dOf a ∈ D' := by
    intro a ha
    have hpa : (pOf a).Prime ∧ N < K * pOf a ∧ pOf a * pOf a ∣ b * a + 1 := by
      simp only [pOf, ha, ↓reduceDIte]; exact Classical.choose_spec (hS a ha).2.1
    have hdiv := div_sqfree_and_bound hNlo (Finset.mem_Icc.mp (hS a ha).1).2 hb_le hpa.2.1 hpa.2.2 (hS a ha).2.2
    refine List.mem_filter.mpr ⟨hD_mem a ha (pOf a) hpa.1 hpa.2.1 hpa.2.2, ?_⟩
    rw [List.all_eq_true]
    intro q hq
    by_cases hqb : q ∣ b
    · simp only [hqb, decide_true, Bool.not_true, Bool.false_or]
      exact isQRBool_of_eq (hqs_pr q hq) hqb hdiv.2.2.2
    · simp [hqb]
  have hS_sub : S ⊆ D'.toFinset.biUnion (fun d => S.filter (fun a => dOf a = d)) := fun a ha =>
    Finset.mem_biUnion.mpr ⟨dOf a, List.mem_toFinset.mpr (hd_in_D' a ha), Finset.mem_filter.mpr ⟨ha, rfl⟩⟩
  let Keys := b.divisors.filter (fun g => Nat.gcd g (b / g) ∣ 2)
  have hkeys_le : Keys.card ≤ (if 4 ∣ b then 2 else 1) * 2 ^ b.primeFactors.card := by
    split_ifs with h4
    · exact count_unitary_keys b hb_pos
    · simpa using count_unitary_keys_not_four_dvd hb_pos h4
  have hSd_le : ∀ d ∈ D'.toFinset, (S.filter (fun a => dOf a = d)).card ≤ Keys.card * (key_extra * w d) := by
    intro d hd
    let Sd := S.filter (fun a => dOf a = d)
    by_cases hne : Sd.Nonempty
    · obtain ⟨a₀, ha₀⟩ := hne
      let r := pOf a₀
      have heq_all : ∀ a ∈ Sd, d * (pOf a) ^ 2 = b * a + 1 ∧ N < K * pOf a := fun a ha => by
        have ⟨haS, hda⟩ := Finset.mem_filter.mp ha
        have hpa : (pOf a).Prime ∧ N < K * pOf a ∧ pOf a * pOf a ∣ b * a + 1 := by
          simp only [pOf, haS, ↓reduceDIte]; exact Classical.choose_spec (hS a haS).2.1
        have hdiv := div_sqfree_and_bound hNlo (Finset.mem_Icc.mp (hS a haS).1).2 hb_le hpa.2.1 hpa.2.2 (hS a haS).2.2
        exact ⟨hda ▸ hdiv.2.2.2, hpa.2.1⟩
      have hr_eq : (d : ℤ) * (r : ℤ) ^ 2 = (b : ℤ) * (a₀ : ℤ) + 1 := by exact_mod_cast (heq_all a₀ ha₀).1
      let gOf (a : ℕ) : ℕ := Int.gcd (b : ℤ) ((pOf a : ℤ) - (r : ℤ))
      have hSd_sub : Sd ⊆ Keys.biUnion (fun g => Sd.filter (fun a => gOf a = g)) := fun a ha => by
        have ha_eq : (d : ℤ) * (pOf a : ℤ) ^ 2 = (b : ℤ) * (a : ℤ) + 1 := by exact_mod_cast (heq_all a ha).1
        have hg_dvd : gOf a ∣ b := by
          have : ((gOf a : ℕ) : ℤ) ∣ (b : ℤ) := Int.gcd_dvd_left ..
          exact_mod_cast this
        have hg_mem : gOf a ∈ Keys :=
          Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hg_dvd, hb_pos.ne'⟩, root_key_valid hb_pos hr_eq ha_eq⟩
        exact Finset.mem_biUnion.mpr ⟨gOf a, hg_mem, Finset.mem_filter.mpr ⟨ha, rfl⟩⟩
      have hdD0 : d ∈ D0 := (List.mem_filter.mp (List.mem_toFinset.mp hd)).1
      calc Sd.card
          ≤ (Keys.biUnion (fun g => Sd.filter (fun a => gOf a = g))).card := Finset.card_le_card hSd_sub
        _ ≤ ∑ g ∈ Keys, (Sd.filter (fun a => gOf a = g)).card := Finset.card_biUnion_le
        _ ≤ ∑ _g ∈ Keys, (key_extra * w d) := by
            apply Finset.sum_le_sum; intro g _
            apply hfibre d hdD0 (Sd.filter (fun a => gOf a = g)) pOf
            · intro a ha
              have haSd := (Finset.mem_filter.mp ha).1
              exact ⟨(Finset.mem_filter.mp haSd).1, (heq_all a haSd).1, (heq_all a haSd).2⟩
            · intro x hx y hy
              have hxSd := (Finset.mem_filter.mp hx).1; have hySd := (Finset.mem_filter.mp hy).1
              have hgx : gOf x = g := (Finset.mem_filter.mp hx).2; have hgy : gOf y = g := (Finset.mem_filter.mp hy).2
              have hxZ : (d : ℤ) * (pOf x : ℤ) ^ 2 = (b : ℤ) * (x : ℤ) + 1 := by exact_mod_cast (heq_all x hxSd).1
              have hyZ : (d : ℤ) * (pOf y : ℤ) ^ 2 = (b : ℤ) * (y : ℤ) + 1 := by exact_mod_cast (heq_all y hySd).1
              exact roots_in_class hr_eq hxZ hyZ (by change gOf x = gOf y; omega)
        _ = Keys.card * (key_extra * w d) := by simp
    · change Sd.card ≤ _; rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
  let S_qs := (qs.filter (fun q => decide (q ∣ b))).toFinset
  let T_tail := b.primeFactors \ (prod0.primeFactors ∪ S_qs)
  have hSqs_sub : S_qs ⊆ b.primeFactors := fun q hq => by
    have ⟨hqm, hqb⟩ := List.mem_filter.mp (List.mem_toFinset.mp hq)
    exact Nat.mem_primeFactors.mpr ⟨hqs_pr q hqm, of_decide_eq_true hqb, hb_pos.ne'⟩
  have hprod0_sub : prod0.primeFactors ⊆ b.primeFactors := Nat.primeFactors_mono hprod0_dvd hb_pos.ne'
  have hdisj_pS : Disjoint prod0.primeFactors S_qs := Finset.disjoint_left.mpr fun q h1 h2 => by
    have hqd := (Nat.mem_primeFactors.mp h1).2.1
    have hqm := (List.mem_filter.mp (List.mem_toFinset.mp h2)).1
    exact hdisj q hqm hqd
  have hpf_card : b.primeFactors.card = prod0.primeFactors.card + S_qs.card + T_tail.card := by
    have hsub : prod0.primeFactors ∪ S_qs ⊆ b.primeFactors := Finset.union_subset hprod0_sub hSqs_sub
    have h1 : T_tail.card + (prod0.primeFactors ∪ S_qs).card = b.primeFactors.card :=
      Finset.card_sdiff_add_card_eq_card hsub
    rw [Finset.card_union_of_disjoint hdisj_pS] at h1; omega
  have hprod_Sqs_dvd : prod0 * (∏ q ∈ S_qs, q) ∣ b := by
    have hcop : Nat.Coprime prod0 (∏ q ∈ S_qs, q) :=
      Nat.Coprime.prod_right fun q hq =>
        ((hqs_pr q (List.mem_filter.mp (List.mem_toFinset.mp hq)).1).coprime_iff_not_dvd.mpr
          (hdisj q (List.mem_filter.mp (List.mem_toFinset.mp hq)).1)).symm
    have hS_dvd : (∏ q ∈ S_qs, q) ∣ b := Finset.prod_primes_dvd b
      (fun q hq => (hqs_pr q (List.mem_filter.mp (List.mem_toFinset.mp hq)).1).prime)
      (fun q hq => of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp hq)).2)
    exact hcop.mul_dvd_of_dvd_of_dvd hprod0_dvd hS_dvd
  have hT_dvd : (∏ q ∈ T_tail, q) ∣ b := Finset.prod_primes_dvd b
    (fun q hq => (Nat.mem_primeFactors.mp (Finset.mem_sdiff.mp hq).1).1.prime)
    (fun q hq => (Nat.mem_primeFactors.mp (Finset.mem_sdiff.mp hq).1).2.1)
  have hcop_T : Nat.Coprime (prod0 * ∏ q ∈ S_qs, q) (∏ q ∈ T_tail, q) := by
    apply Nat.Coprime.prod_right; intro q hq
    have ⟨hqb, hqnot⟩ := Finset.mem_sdiff.mp hq
    have hqpr := (Nat.mem_primeFactors.mp hqb).1
    have hqn1 : ¬ q ∣ prod0 := fun hd => hqnot (Finset.mem_union_left _ (Nat.mem_primeFactors.mpr ⟨hqpr, hd, hprod0_pos.ne'⟩))
    have hqn2 : q ∉ S_qs := fun hm => hqnot (Finset.mem_union_right _ hm)
    apply Nat.Coprime.mul_left
    · exact (hqpr.coprime_iff_not_dvd.mpr hqn1).symm
    · apply Nat.Coprime.prod_left; intro r hr
      have hrpr := hqs_pr r (List.mem_filter.mp (List.mem_toFinset.mp hr)).1
      exact (hrpr.coprime_iff_not_dvd.mpr fun hd => by
        rcases hqpr.eq_one_or_self_of_dvd r hd with h1 | heq
        · exact hrpr.ne_one h1
        · exact hqn2 (heq ▸ hr))
  have hall_dvd : (prod0 * ∏ q ∈ S_qs, q) * (∏ q ∈ T_tail, q) ∣ b :=
    hcop_T.mul_dvd_of_dvd_of_dvd hprod_Sqs_dvd hT_dvd
  have hprod_Sqs_pos : 0 < prod0 * ∏ q ∈ S_qs, q :=
    Nat.mul_pos hprod0_pos (Finset.prod_pos fun q hq => (hqs_pr q (List.mem_filter.mp (List.mem_toFinset.mp hq)).1).pos)
  have hT_le_rem : (∏ q ∈ T_tail, q) ≤ N_hi / (prod0 * ∏ q ∈ S_qs, q) := by
    apply (Nat.le_div_iff_mul_le hprod_Sqs_pos).mpr; rw [mul_comm]
    exact le_trans (Nat.le_of_dvd hb_pos hall_dvd) hb_le_hi
  have hrem_lt : N_hi / (prod0 * ∏ q ∈ S_qs, q) < tailList.prod :=
    lt_of_le_of_lt (Nat.div_le_self _ _) htail_prod
  have hT_card : T_tail.card ≤ maxTailOfList tailList (N_hi / (prod0 * ∏ q ∈ S_qs, q)) := by
    apply tail_card_le_maxTail tailList htail_pos htail_ch
    · intro q hq; exact (Nat.mem_primeFactors.mp (Finset.mem_sdiff.mp hq).1).1
    · intro hne q hq
      have ⟨hqb, hqnot⟩ := Finset.mem_sdiff.mp hq
      have ⟨hqpr, hqd, _⟩ := Nat.mem_primeFactors.mp hqb
      have hqn1 : ¬ q ∣ prod0 := fun hd => hqnot (Finset.mem_union_left _ (Nat.mem_primeFactors.mpr ⟨hqpr, hd, hprod0_pos.ne'⟩))
      have hqnqs : q ∉ qs := fun hm => hqnot (Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hm, decide_eq_true hqd⟩)))
      exact htail_cover q hqpr hqd hqn1 hqnqs hne
    · exact hT_le_rem
    · exact hrem_lt
  have hqr := qrTree_sound N_hi tailList w mult_base bound b hb_pos hb_le_hi hN_ne qs prod0 0 D0
    hqs_pr hqs_nd hprod0_dvd hprod0_pos hprod0_no25 hdisj hcheck
  dsimp only at hqr; simp only [zero_add] at hqr
  have hD'_nd : D'.Nodup := hD0_nd.filter _
  have hsum_D' : ∑ d ∈ D'.toFinset, w d = (D'.map w).sum := List.sum_toFinset w hD'_nd
  calc S.card
      ≤ (D'.toFinset.biUnion (fun d => S.filter (fun a => dOf a = d))).card := Finset.card_le_card hS_sub
    _ ≤ ∑ d ∈ D'.toFinset, (S.filter (fun a => dOf a = d)).card := Finset.card_biUnion_le
    _ ≤ ∑ d ∈ D'.toFinset, Keys.card * (key_extra * w d) := Finset.sum_le_sum hSd_le
    _ = Keys.card * key_extra * (∑ d ∈ D'.toFinset, w d) := by
        rw [← Finset.mul_sum]; ring_nf; rw [← Finset.mul_sum]; ring
    _ = Keys.card * key_extra * (D'.map w).sum := by rw [hsum_D']
    _ ≤ mult_base * 2 ^ (S_qs.card + maxTailOfList tailList (N_hi / (prod0 * ∏ q ∈ S_qs, q))) * (D'.map w).sum := by
        apply Nat.mul_le_mul_right
        calc Keys.card * key_extra
            ≤ (if 4 ∣ b then 2 else 1) * 2 ^ b.primeFactors.card * key_extra := Nat.mul_le_mul_right _ hkeys_le
          _ = ((if 4 ∣ b then 2 else 1) * key_extra * 2 ^ prod0.primeFactors.card) * 2 ^ (S_qs.card + T_tail.card) := by
              rw [hpf_card, pow_add, pow_add]; ring
          _ ≤ mult_base * 2 ^ (S_qs.card + maxTailOfList tailList (N_hi / (prod0 * ∏ q ∈ S_qs, q))) :=
              Nat.mul_le_mul hmult (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left hT_card _))
    _ ≤ bound := hqr

private lemma fibre_mod25_le_two {N K b d : ℕ} (hb : 0 < b) (hK : K ≤ 48) (hd : 2 ≤ d) (h5 : ¬ 5 ∣ b)
    (T : Finset ℕ) (p : ℕ → ℕ)
    (hdom : ∀ a ∈ T, a ≤ N)
    (heq : ∀ a ∈ T, d * (p a) ^ 2 = b * a + 1)
    (hmod2 : ∀ a ∈ T, (b * a + 1) % 25 = 2)
    (hbig : ∀ a ∈ T, N < K * p a)
    (hdiv : ∀ x ∈ T, ∀ y ∈ T, (b : ℤ) ∣ 2 * ((p y : ℤ) - (p x : ℤ))) :
    T.card ≤ 2 := by
  let T1 := T.filter (fun a => p a % 25 ≤ 12)
  let T2 := T.filter (fun a => ¬ p a % 25 ≤ 12)
  have hpart : T1.card + T2.card = T.card := Finset.card_filter_add_card_filter_not _
  have hone : ∀ (U : Finset ℕ), U ⊆ T → (∀ x ∈ U, ∀ y ∈ U, (p x % 25 ≤ 12) = (p y % 25 ≤ 12)) → U.card ≤ 1 := by
    intro U hUT htag
    apply Finset.card_le_one.mpr
    intro x hx y hy
    by_contra hne
    have hpx_ne : p x ≠ p y := fun hp => by
      have h1 := heq x (hUT hx); have h2 := heq y (hUT hy); rw [hp] at h1
      have : b * x = b * y := by omega
      exact hne (Nat.eq_of_mul_eq_mul_left hb this)
    suffices ∀ u v, u ∈ U → v ∈ U → p u < p v → False by
      rcases lt_or_gt_of_ne hpx_ne with h | h
      · exact this x y hx hy h
      · exact this y x hy hx h
    intro u v hu hv hlt
    have hbuv : b ∣ 2 * (p v - p u) := by
      have hZ := hdiv u (hUT hu) v (hUT hv)
      have hsub : (2 : ℤ) * ((p v : ℤ) - (p u : ℤ)) = ((2 * (p v - p u) : ℕ) : ℤ) := by
        zify [hlt.le]
      rw [hsub] at hZ; exact Int.natCast_dvd_natCast.mp hZ
    have h25uv : 25 ∣ 2 * (p v - p u) := by
      have hmod := root_tag_mod25 (heq u (hUT hu) ▸ hmod2 u (hUT hu)) (heq v (hUT hv) ▸ hmod2 v (hUT hv)) (htag u hu v hv)
      have h25_sub : 25 ∣ p v - p u := Nat.dvd_of_mod_eq_zero (by change p u % 25 = p v % 25 at hmod; omega)
      exact dvd_mul_of_dvd_right h25_sub 2
    have hcop25b : Nat.Coprime 25 b := by
      rw [show (25 : ℕ) = 5 ^ 2 by decide]
      exact (Nat.prime_five.coprime_iff_not_dvd.mpr h5).pow_left 2
    have h25b : 25 * b ∣ 2 * (p v - p u) := hcop25b.mul_dvd_of_dvd_of_dvd h25uv hbuv
    have hmod_25b : 2 * p u ≡ 2 * p v [MOD 25 * b] := by
      obtain ⟨k, hk⟩ := h25b
      have hsub : 2 * p v = 2 * p u + 25 * b * k := by omega
      change (2 * p u) % (25 * b) = (2 * p v) % (25 * b)
      rw [hsub, Nat.add_mul_mod_self_left]
    exact fibre_spacing_mod25 hb hK hd (hdom v (hUT hv)) (heq u (hUT hu)) (heq v (hUT hv))
      (hbig u (hUT hu)) hlt hmod_25b
  have h1 := hone T1 (Finset.filter_subset _ _) (fun x hx y hy => by
    simp [(Finset.mem_filter.mp hx).2, (Finset.mem_filter.mp hy).2])
  have h2 := hone T2 (Finset.filter_subset _ _) (fun x hx y hy => by
    simp [(Finset.mem_filter.mp hx).2, (Finset.mem_filter.mp hy).2])
  omega

private lemma fibre_odd_le {N K b d : ℕ} (hN : 0 < N) (hb : 0 < b) (hd : 0 < d) (hodd : ¬ 2 ∣ b)
    (T : Finset ℕ) (p : ℕ → ℕ)
    (hdom : ∀ a ∈ T, a ≤ N) (heq : ∀ a ∈ T, d * (p a) ^ 2 = b * a + 1)
    (hbig : ∀ a ∈ T, N < K * p a) (hdiv : ∀ x ∈ T, ∀ y ∈ T, (b : ℤ) ∣ 2 * ((p y : ℤ) - (p x : ℤ))) :
    T.card ≤ 1 + K / (2 * d) := by
  have hw : K * b ≤ 2 * d * b * (1 + K / (2 * d)) := by
    have h1 : K < (K / (2 * d)) * (2 * d) + 2 * d := Nat.lt_div_mul_add (by omega)
    have h2 : K ≤ 2 * d * (1 + K / (2 * d)) := by nlinarith
    calc K * b ≤ 2 * d * (1 + K / (2 * d)) * b := Nat.mul_le_mul_right b h2
      _ = 2 * d * b * (1 + K / (2 * d)) := by ring
  refine fibre_card_le_general hN hb hd hb hw T p hdom heq hbig (fun x hx y hy hle => ?_)
  have hZ := hdiv x hx y hy
  have hsub : (2 : ℤ) * ((p y : ℤ) - (p x : ℤ)) = ((2 * (p y - p x) : ℕ) : ℤ) := by zify [hle]
  rw [hsub] at hZ
  have hN2 : b ∣ 2 * (p y - p x) := Int.natCast_dvd_natCast.mp hZ
  have hcop : Nat.Coprime b 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr hodd).symm
  exact hcop.dvd_of_dvd_mul_left hN2

private lemma fibre_even_le {N K b d : ℕ} (hN : 0 < N) (hb : 0 < b) (hd : 0 < d) (heven : 2 ∣ b)
    (T : Finset ℕ) (p : ℕ → ℕ)
    (hdom : ∀ a ∈ T, a ≤ N) (heq : ∀ a ∈ T, d * (p a) ^ 2 = b * a + 1)
    (hbig : ∀ a ∈ T, N < K * p a) (hdiv : ∀ x ∈ T, ∀ y ∈ T, (b : ℤ) ∣ 2 * ((p y : ℤ) - (p x : ℤ))) :
    T.card ≤ 1 + K / d := by
  have hb2_pos : 0 < b / 2 := by obtain ⟨k, rfl⟩ := heven; omega
  have hb_eq : 2 * (b / 2) = b := Nat.mul_div_cancel' heven
  have hw : K * b ≤ 2 * d * (b / 2) * (1 + K / d) := by
    have h1 : K < (K / d) * d + d := Nat.lt_div_mul_add hd
    have h2 : K ≤ d * (1 + K / d) := by nlinarith
    calc K * b ≤ d * (1 + K / d) * b := Nat.mul_le_mul_right b h2
      _ = d * (2 * (b / 2)) * (1 + K / d) := by rw [hb_eq]; ring
      _ = 2 * d * (b / 2) * (1 + K / d) := by ring
  refine fibre_card_le_general hN hb hd hb2_pos hw T p hdom heq hbig (fun x hx y hy hle => ?_)
  have hZ := hdiv x hx y hy
  have hsub : (2 : ℤ) * ((p y : ℤ) - (p x : ℤ)) = ((2 * (p y - p x) : ℕ) : ℤ) := by zify [hle]
  rw [hsub] at hZ
  have hN2 : 2 * (b / 2) ∣ 2 * (p y - p x) := by rw [hb_eq]; exact Int.natCast_dvd_natCast.mp hZ
  exact (Nat.mul_dvd_mul_iff_left (by decide)).mp hN2

private lemma D_sqf_40_nd : D_sqf_40.Nodup := (List.nodup_range (n := 1601)).filter _

private lemma D_sqf_48_nd : D_sqf_48.Nodup := (List.nodup_range (n := 2305)).filter _

private lemma D_mod25_40_nd : D_mod25_40.Nodup := (List.nodup_range (n := 1601)).filter _

private lemma D_mod25_48_nd : D_mod25_48.Nodup := (List.nodup_range (n := 2305)).filter _

private lemma mem_D_sqf_of_div {K d : ℕ} (hK : K = 40 ∨ K = 48) (hd1 : 1 ≤ d) (hdle : d ≤ K * K) (hsq : Squarefree d) :
    (K = 40 → d ∈ D_sqf_40) ∧ (K = 48 → d ∈ D_sqf_48) := by
  refine ⟨fun h40 => ?_, fun h48 => ?_⟩
  · subst h40; exact List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), by simp [hd1, isSqfreeBool_of_sqfree hsq]⟩
  · subst h48; exact List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), by simp [hd1, isSqfreeBool_of_sqfree hsq]⟩

private lemma mem_D_mod25_of_div {K d p : ℕ} (hK : K = 40 ∨ K = 48) (hd1 : 1 ≤ d) (hdle : d ≤ K * K)
    (hsq : Squarefree d) (hmod2 : (d * p ^ 2) % 25 = 2) :
    (K = 40 → d ∈ D_mod25_40) ∧ (K = 48 → d ∈ D_mod25_48) := by
  have hd5 := mod25_div_rem hmod2
  refine ⟨fun h40 => ?_, fun h48 => ?_⟩
  · subst h40; refine List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq]
    exact ⟨⟨hd1, hd5⟩, isSqfreeBool_of_sqfree hsq⟩
  · subst h48; refine List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq]
    exact ⟨⟨hd1, hd5⟩, isSqfreeBool_of_sqfree hsq⟩

private lemma prime_cover_helper {q bound : ℕ} (L : List ℕ) (hq : q.Prime) (hnot : q ∉ L)
    (hchk : ∀ n : Fin bound, n.val.Prime → n.val ∈ L) : bound ≤ q := by
  by_contra hlt; push Not at hlt
  exact hnot (hchk ⟨q, hlt⟩ hq)

private lemma large_mod25_cop_impl {N K b : ℕ} (S : Finset ℕ) (hNlo : 5000000 < N) (hNhi : N < 160000000)
    (hb : b ∈ Icc 1 N) (h2b : ¬ 2 ∣ b) (h3b : ¬ 3 ∣ b) (h5b : ¬ 5 ∣ b)
    (hS : ∀ a ∈ S, a ∈ Icc 1 N ∧ (a * b + 1) % 25 = 2 ∧
      (∃ p, p.Prime ∧ N < K * p ∧ p * p ∣ a * b + 1) ∧
      (∀ q, q.Prime → K * q ≤ N → ¬ q * q ∣ a * b + 1)) :
    (N ≤ 10000000 → K = 40 → S.card ≤ 6528) ∧
    (N ≤ 40000000 → K = 40 → S.card ≤ 13024) ∧
    (K = 48 → S.card ≤ 37440) := by
  have hb_pos : 0 < b := (Finset.mem_Icc.mp hb).1
  have hb_le : b ≤ N := (Finset.mem_Icc.mp hb).2
  have h4b : ¬ 4 ∣ b := fun h => h2b (dvd_trans ⟨2, rfl⟩ h)
  have hS' : ∀ a ∈ S, a ∈ Icc 1 N ∧ (∃ p, p.Prime ∧ N < K * p ∧ p * p ∣ b * a + 1) ∧
      (∀ q, q.Prime → K * q ≤ N → ¬ q * q ∣ b * a + 1) := fun a ha => by
    have ⟨h1, _, h3, h4⟩ := hS a ha; simpa [mul_comm b a] using And.intro h1 (And.intro h3 h4)
  have hDmem_base : ∀ (K0 : ℕ), K = K0 → (K0 = 40 ∨ K0 = 48) →
      ∀ a ∈ S, ∀ p : ℕ, p.Prime → N < K * p → p * p ∣ b * a + 1 →
      1 ≤ (b * a + 1) / (p * p) ∧ (b * a + 1) / (p * p) ≤ K0 * K0 ∧
      Squarefree ((b * a + 1) / (p * p)) ∧ (((b * a + 1) / (p * p)) * p ^ 2) % 25 = 2 := by
    intro K0 hKeq hK4048 a ha p _ hbig hpd
    have hdiv := div_sqfree_and_bound (by rcases hK4048 with rfl | rfl <;> omega)
      (Finset.mem_Icc.mp (hS a ha).1).2 hb_le (hKeq ▸ hbig) hpd (by simpa [hKeq, mul_comm b a] using (hS a ha).2.2.2)
    exact ⟨hdiv.1, hdiv.2.1, hdiv.2.2.1, by rw [hdiv.2.2.2, mul_comm b a]; exact (hS a ha).2.1⟩
  have hfib_base : ∀ (K0 : ℕ), K = K0 → K0 ≤ 48 → ∀ d, (d % 5 = 2 ∨ d % 5 = 3) →
      ∀ (T : Finset ℕ) (p : ℕ → ℕ),
      (∀ a ∈ T, a ∈ S ∧ d * (p a) ^ 2 = b * a + 1 ∧ N < K * p a) →
      (∀ x ∈ T, ∀ y ∈ T, (b : ℤ) ∣ 2 * ((p y : ℤ) - (p x : ℤ))) → T.card ≤ 2 * 1 := by
    intro K0 hKeq hK48 d hd5 T p hT hdiv
    have hd2 : 2 ≤ d := by omega
    simpa using fibre_mod25_le_two hb_pos hK48 hd2 h5b T p
      (fun a ha => (Finset.mem_Icc.mp (hS a (hT a ha).1).1).2)
      (fun a ha => (hT a ha).2.1)
      (fun a ha => by rw [mul_comm b a]; exact (hS a (hT a ha).1).2.1)
      (fun a ha => hKeq ▸ (hT a ha).2.2) hdiv
  refine ⟨fun h10 hK => ?_, fun h40 hK => ?_, fun hK => ?_⟩
  · refine large_prime_qr_master (K := 40) (N_hi := 10000000) (prod0 := 1) (mult_base := 2) (key_extra := 2)
      [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47] [53, 59, 61, 67] D_mod25_40 (fun _ => 1)
      (by omega) h10 (fun heq => by subst heq; exact ⟨400000, by norm_num⟩) hb
      (by decide) (by decide) (one_dvd b) (by decide) (by decide) (by decide)
      (by decide) prime_chain_53 (fun q hq hqb _ hnot _ => by
        have hchk : ∀ n : Fin 53, n.val.Prime → n.val ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47] : List ℕ) := by decide +kernel
        exact prime_cover_helper _ hq (fun hm => by
          rcases List.mem_cons.mp hm with rfl | hm1
          · exact h2b hqb
          · rcases List.mem_cons.mp hm1 with rfl | hm2
            · exact h3b hqb
            · rcases List.mem_cons.mp hm2 with rfl | hr
              · exact h5b hqb
              · exact hnot hr) hchk)
      (by decide) D_mod25_40_nd (by simp [h4b] <;> decide +kernel) cert_ib_cop_10M S (hK ▸ hS')
      (fun a ha p hp hbig hpd => by
        have h := hDmem_base 40 hK (Or.inl rfl) a ha p hp (hK ▸ hbig) hpd
        exact (mem_D_mod25_of_div (Or.inl rfl) h.1 h.2.1 h.2.2.1 h.2.2.2).1 rfl)
      (fun d hd T p hT hdiv => hfib_base 40 hK (by decide) d (by
        have := (List.mem_filter.mp hd).2; simp at this; exact this.1.2) T p
        (fun a ha => ⟨(hT a ha).1, (hT a ha).2.1, hK ▸ (hT a ha).2.2⟩) hdiv)
  · refine large_prime_qr_master (K := 40) (N_hi := 40000000) (prod0 := 1) (mult_base := 2) (key_extra := 2)
      [7, 11, 13, 17, 19, 23, 29, 31] [37, 41, 43, 47, 53] D_mod25_40 (fun _ => 1)
      (by omega) h40 (fun heq => by subst heq; exact ⟨1600000, by norm_num⟩) hb
      (by decide) (by decide) (one_dvd b) (by decide) (by decide) (by decide)
      (by decide) prime_chain_37 (fun q hq hqb _ hnot _ => by
        have hchk : ∀ n : Fin 37, n.val.Prime → n.val ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ) := by decide +kernel
        exact prime_cover_helper _ hq (fun hm => by
          rcases List.mem_cons.mp hm with rfl | hm1
          · exact h2b hqb
          · rcases List.mem_cons.mp hm1 with rfl | hm2
            · exact h3b hqb
            · rcases List.mem_cons.mp hm2 with rfl | hr
              · exact h5b hqb
              · exact hnot hr) hchk)
      (by decide) D_mod25_40_nd (by simp [h4b] <;> decide +kernel) cert_ib_cop_40M S (hK ▸ hS')
      (fun a ha p hp hbig hpd => by
        have h := hDmem_base 40 hK (Or.inl rfl) a ha p hp (hK ▸ hbig) hpd
        exact (mem_D_mod25_of_div (Or.inl rfl) h.1 h.2.1 h.2.2.1 h.2.2.2).1 rfl)
      (fun d hd T p hT hdiv => hfib_base 40 hK (by decide) d (by
        have := (List.mem_filter.mp hd).2; simp at this; exact this.1.2) T p
        (fun a ha => ⟨(hT a ha).1, (hT a ha).2.1, hK ▸ (hT a ha).2.2⟩) hdiv)
  · refine large_prime_qr_master (K := 48) (N_hi := 160000000) (prod0 := 1) (mult_base := 2) (key_extra := 2)
      [7, 11, 13, 17, 19, 23] [29, 31, 37, 41, 43, 47] D_mod25_48 (fun _ => 1)
      (by omega) hNhi.le (fun heq => by subst heq; exact ⟨6400000, by norm_num⟩) hb
      (by decide) (by decide) (one_dvd b) (by decide) (by decide) (by decide)
      (by decide) prime_chain_29 (fun q hq hqb _ hnot _ => by
        have hchk : ∀ n : Fin 29, n.val.Prime → n.val ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23] : List ℕ) := by decide +kernel
        exact prime_cover_helper _ hq (fun hm => by
          rcases List.mem_cons.mp hm with rfl | hm1
          · exact h2b hqb
          · rcases List.mem_cons.mp hm1 with rfl | hm2
            · exact h3b hqb
            · rcases List.mem_cons.mp hm2 with rfl | hr
              · exact h5b hqb
              · exact hnot hr) hchk)
      (by decide) D_mod25_48_nd (by simp [h4b] <;> decide +kernel) cert_ib_cop_160M S (hK ▸ hS')
      (fun a ha p hp hbig hpd => by
        have h := hDmem_base 48 hK (Or.inr rfl) a ha p hp (hK ▸ hbig) hpd
        exact (mem_D_mod25_of_div (Or.inr rfl) h.1 h.2.1 h.2.2.1 h.2.2.2).2 rfl)
      (fun d hd T p hT hdiv => hfib_base 48 hK (by decide) d (by
        have := (List.mem_filter.mp hd).2; simp at this; exact this.1.2) T p
        (fun a ha => ⟨(hT a ha).1, (hT a ha).2.1, hK ▸ (hT a ha).2.2⟩) hdiv)

private lemma large_mod25_even_impl {N K b : ℕ} (S : Finset ℕ) (hNlo : 5000000 < N) (hNhi : N < 160000000)
    (hb : b ∈ Icc 1 N) (h2b : 2 ∣ b) (h5b : ¬ 5 ∣ b)
    (hS : ∀ a ∈ S, a ∈ Icc 1 N ∧ (a * b + 1) % 25 = 2 ∧
      (∃ p, p.Prime ∧ N < K * p ∧ p * p ∣ a * b + 1) ∧
      (∀ q, q.Prime → K * q ≤ N → ¬ q * q ∣ a * b + 1)) :
    (N ≤ 10000000 → K = 40 → S.card ≤ 8896) ∧
    (N ≤ 40000000 → K = 40 → S.card ≤ 17792) ∧
    (K = 48 → S.card ≤ 49920) := by
  have hb_pos : 0 < b := (Finset.mem_Icc.mp hb).1
  have hb_le : b ≤ N := (Finset.mem_Icc.mp hb).2
  have hS' : ∀ a ∈ S, a ∈ Icc 1 N ∧ (∃ p, p.Prime ∧ N < K * p ∧ p * p ∣ b * a + 1) ∧
      (∀ q, q.Prime → K * q ≤ N → ¬ q * q ∣ b * a + 1) := fun a ha => by
    have ⟨h1, _, h3, h4⟩ := hS a ha; simpa [mul_comm b a] using And.intro h1 (And.intro h3 h4)
  have hDmem_base : ∀ (K0 : ℕ), K = K0 → (K0 = 40 ∨ K0 = 48) →
      ∀ a ∈ S, ∀ p : ℕ, p.Prime → N < K * p → p * p ∣ b * a + 1 →
      1 ≤ (b * a + 1) / (p * p) ∧ (b * a + 1) / (p * p) ≤ K0 * K0 ∧
      Squarefree ((b * a + 1) / (p * p)) ∧ (((b * a + 1) / (p * p)) * p ^ 2) % 25 = 2 ∧
      ((b * a + 1) / (p * p)) % 2 = 1 ∧ (4 ∣ b → ((b * a + 1) / (p * p)) % 4 = 1) := by
    intro K0 hKeq hK4048 a ha p hp hbig hpd
    have hdiv := div_sqfree_and_bound (by rcases hK4048 with rfl | rfl <;> omega)
      (Finset.mem_Icc.mp (hS a ha).1).2 hb_le (hKeq ▸ hbig) hpd (by simpa [hKeq, mul_comm b a] using (hS a ha).2.2.2)
    have hqr2 := isQRBool_of_eq Nat.prime_two h2b hdiv.2.2.2
    simp only [isQRBool, beq_self_eq_true, ↓reduceIte, beq_iff_eq] at hqr2
    have hp2 : 2 < p := by subst hKeq; rcases hK4048 with rfl | rfl <;> omega
    exact ⟨hdiv.1, hdiv.2.1, hdiv.2.2.1, by rw [hdiv.2.2.2, mul_comm b a]; exact (hS a ha).2.1,
      hqr2, fun h4 => div_mod4_eq_one_of_four_dvd h4 hp hp2 hdiv.2.2.2⟩
  have hfib_base : ∀ (K0 : ℕ), K = K0 → K0 ≤ 48 → ∀ d, (d % 5 = 2 ∨ d % 5 = 3) →
      ∀ (T : Finset ℕ) (p : ℕ → ℕ),
      (∀ a ∈ T, a ∈ S ∧ d * (p a) ^ 2 = b * a + 1 ∧ N < K * p a) →
      (∀ x ∈ T, ∀ y ∈ T, (b : ℤ) ∣ 2 * ((p y : ℤ) - (p x : ℤ))) → T.card ≤ 2 * 1 := by
    intro K0 hKeq hK48 d hd5 T p hT hdiv
    simpa using fibre_mod25_le_two hb_pos hK48 (by omega) h5b T p
      (fun a ha => (Finset.mem_Icc.mp (hS a (hT a ha).1).1).2)
      (fun a ha => (hT a ha).2.1)
      (fun a ha => by rw [mul_comm b a]; exact (hS a (hT a ha).1).2.1)
      (fun a ha => hKeq ▸ (hT a ha).2.2) hdiv
  refine ⟨fun h10 hK => ?_, fun h40 hK => ?_, fun hK => ?_⟩
  · by_cases h4b : 4 ∣ b
    · refine large_prime_qr_master (K := 40) (N_hi := 10000000) (prod0 := 4) (mult_base := 8) (key_extra := 2)
        [3, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47] [53, 59, 61, 67]
        (D_mod25_40.filter (fun d => d % 4 == 1)) (fun _ => 1)
        (by omega) h10 (fun heq => by subst heq; exact ⟨400000, by norm_num⟩) hb
        (by decide) (by decide) h4b (by decide) (by decide) (by decide)
        (by decide) prime_chain_53 (fun q hq hqb hqn4 hnot _ => by
          have hchk : ∀ n : Fin 53, n.val.Prime → n.val ∈ ([2, 5, 3, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47] : List ℕ) := by decide +kernel
          exact prime_cover_helper _ hq (fun hm => by
            rcases List.mem_cons.mp hm with rfl | hm1
            · exact hqn4 (by decide)
            · rcases List.mem_cons.mp hm1 with rfl | hr
              · exact h5b hqb
              · exact hnot hr) hchk)
        (by decide) (D_mod25_40_nd.filter _) (by simp [h4b] <;> decide +kernel) cert_ib_even4_10M S (hK ▸ hS')
        (fun a ha p hp hbig hpd => by
          have h := hDmem_base 40 hK (Or.inl rfl) a ha p hp (hK ▸ hbig) hpd
          exact List.mem_filter.mpr ⟨(mem_D_mod25_of_div (Or.inl rfl) h.1 h.2.1 h.2.2.1 h.2.2.2.1).1 rfl, by simp [h.2.2.2.2.2 h4b]⟩)
        (fun d hd T p hT hdiv => hfib_base 40 hK (by decide) d (by
          have := (List.mem_filter.mp (List.mem_filter.mp hd).1).2; simp at this; exact this.1.2) T p
          (fun a ha => ⟨(hT a ha).1, (hT a ha).2.1, hK ▸ (hT a ha).2.2⟩) hdiv)
    · refine le_trans (large_prime_qr_master (K := 40) (N_hi := 10000000) (prod0 := 2) (mult_base := 4) (key_extra := 2)
        [3, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47] [53, 59, 61, 67]
        (D_mod25_40.filter (fun d => d % 2 == 1)) (fun _ => 1)
        (by omega) h10 (fun heq => by subst heq; exact ⟨400000, by norm_num⟩) hb
        (by decide) (by decide) h2b (by decide) (by decide) (by decide)
        (by decide) prime_chain_53 (fun q hq hqb hqn2 hnot _ => by
          have hchk : ∀ n : Fin 53, n.val.Prime → n.val ∈ ([2, 5, 3, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47] : List ℕ) := by decide +kernel
          exact prime_cover_helper _ hq (fun hm => by
            rcases List.mem_cons.mp hm with rfl | hm1
            · exact hqn2 (by decide)
            · rcases List.mem_cons.mp hm1 with rfl | hr
              · exact h5b hqb
              · exact hnot hr) hchk)
        (by decide) (D_mod25_40_nd.filter _) (by simp [h4b] <;> decide +kernel) cert_ib_even2_10M S (hK ▸ hS')
        (fun a ha p hp hbig hpd => by
          have h := hDmem_base 40 hK (Or.inl rfl) a ha p hp (hK ▸ hbig) hpd
          exact List.mem_filter.mpr ⟨(mem_D_mod25_of_div (Or.inl rfl) h.1 h.2.1 h.2.2.1 h.2.2.2.1).1 rfl, by simp [h.2.2.2.2.1]⟩)
        (fun d hd T p hT hdiv => hfib_base 40 hK (by decide) d (by
          have := (List.mem_filter.mp (List.mem_filter.mp hd).1).2; simp at this; exact this.1.2) T p
          (fun a ha => ⟨(hT a ha).1, (hT a ha).2.1, hK ▸ (hT a ha).2.2⟩) hdiv)) (by decide)
  · by_cases h4b : 4 ∣ b
    · refine large_prime_qr_master (K := 40) (N_hi := 40000000) (prod0 := 4) (mult_base := 8) (key_extra := 2)
        [3, 7, 11, 13, 17, 19, 23, 29, 31] [37, 41, 43, 47, 53]
        (D_mod25_40.filter (fun d => d % 4 == 1)) (fun _ => 1)
        (by omega) h40 (fun heq => by subst heq; exact ⟨1600000, by norm_num⟩) hb
        (by decide) (by decide) h4b (by decide) (by decide) (by decide)
        (by decide) prime_chain_37 (fun q hq hqb hqn4 hnot _ => by
          have hchk : ∀ n : Fin 37, n.val.Prime → n.val ∈ ([2, 5, 3, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ) := by decide +kernel
          exact prime_cover_helper _ hq (fun hm => by
            rcases List.mem_cons.mp hm with rfl | hm1
            · exact hqn4 (by decide)
            · rcases List.mem_cons.mp hm1 with rfl | hr
              · exact h5b hqb
              · exact hnot hr) hchk)
        (by decide) (D_mod25_40_nd.filter _) (by simp [h4b] <;> decide +kernel) cert_ib_even4_40M S (hK ▸ hS')
        (fun a ha p hp hbig hpd => by
          have h := hDmem_base 40 hK (Or.inl rfl) a ha p hp (hK ▸ hbig) hpd
          exact List.mem_filter.mpr ⟨(mem_D_mod25_of_div (Or.inl rfl) h.1 h.2.1 h.2.2.1 h.2.2.2.1).1 rfl, by simp [h.2.2.2.2.2 h4b]⟩)
        (fun d hd T p hT hdiv => hfib_base 40 hK (by decide) d (by
          have := (List.mem_filter.mp (List.mem_filter.mp hd).1).2; simp at this; exact this.1.2) T p
          (fun a ha => ⟨(hT a ha).1, (hT a ha).2.1, hK ▸ (hT a ha).2.2⟩) hdiv)
    · refine le_trans (large_prime_qr_master (K := 40) (N_hi := 40000000) (prod0 := 2) (mult_base := 4) (key_extra := 2)
        [3, 7, 11, 13, 17, 19, 23, 29, 31] [37, 41, 43, 47, 53]
        (D_mod25_40.filter (fun d => d % 2 == 1)) (fun _ => 1)
        (by omega) h40 (fun heq => by subst heq; exact ⟨1600000, by norm_num⟩) hb
        (by decide) (by decide) h2b (by decide) (by decide) (by decide)
        (by decide) prime_chain_37 (fun q hq hqb hqn2 hnot _ => by
          have hchk : ∀ n : Fin 37, n.val.Prime → n.val ∈ ([2, 5, 3, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ) := by decide +kernel
          exact prime_cover_helper _ hq (fun hm => by
            rcases List.mem_cons.mp hm with rfl | hm1
            · exact hqn2 (by decide)
            · rcases List.mem_cons.mp hm1 with rfl | hr
              · exact h5b hqb
              · exact hnot hr) hchk)
        (by decide) (D_mod25_40_nd.filter _) (by simp [h4b] <;> decide +kernel) cert_ib_even2_40M S (hK ▸ hS')
        (fun a ha p hp hbig hpd => by
          have h := hDmem_base 40 hK (Or.inl rfl) a ha p hp (hK ▸ hbig) hpd
          exact List.mem_filter.mpr ⟨(mem_D_mod25_of_div (Or.inl rfl) h.1 h.2.1 h.2.2.1 h.2.2.2.1).1 rfl, by simp [h.2.2.2.2.1]⟩)
        (fun d hd T p hT hdiv => hfib_base 40 hK (by decide) d (by
          have := (List.mem_filter.mp (List.mem_filter.mp hd).1).2; simp at this; exact this.1.2) T p
          (fun a ha => ⟨(hT a ha).1, (hT a ha).2.1, hK ▸ (hT a ha).2.2⟩) hdiv)) (by decide)
  · by_cases h4b : 4 ∣ b
    · refine le_trans (large_prime_qr_master (K := 48) (N_hi := 160000000) (prod0 := 4) (mult_base := 8) (key_extra := 2)
        [3, 7, 11, 13, 17, 19, 23] [29, 31, 37, 41, 43, 47]
        (D_mod25_48.filter (fun d => d % 4 == 1)) (fun _ => 1)
        (by omega) hNhi.le (fun heq => by subst heq; exact ⟨6400000, by norm_num⟩) hb
        (by decide) (by decide) h4b (by decide) (by decide) (by decide)
        (by decide) prime_chain_29 (fun q hq hqb hqn4 hnot _ => by
          have hchk : ∀ n : Fin 29, n.val.Prime → n.val ∈ ([2, 5, 3, 7, 11, 13, 17, 19, 23] : List ℕ) := by decide +kernel
          exact prime_cover_helper _ hq (fun hm => by
            rcases List.mem_cons.mp hm with rfl | hm1
            · exact hqn4 (by decide)
            · rcases List.mem_cons.mp hm1 with rfl | hr
              · exact h5b hqb
              · exact hnot hr) hchk)
        (by decide) (D_mod25_48_nd.filter _) (by simp [h4b] <;> decide +kernel) cert_ib_even4_160M S (hK ▸ hS')
        (fun a ha p hp hbig hpd => by
          have h := hDmem_base 48 hK (Or.inr rfl) a ha p hp (hK ▸ hbig) hpd
          exact List.mem_filter.mpr ⟨(mem_D_mod25_of_div (Or.inr rfl) h.1 h.2.1 h.2.2.1 h.2.2.2.1).2 rfl, by simp [h.2.2.2.2.2 h4b]⟩)
        (fun d hd T p hT hdiv => hfib_base 48 hK (by decide) d (by
          have := (List.mem_filter.mp (List.mem_filter.mp hd).1).2; simp at this; exact this.1.2) T p
          (fun a ha => ⟨(hT a ha).1, (hT a ha).2.1, hK ▸ (hT a ha).2.2⟩) hdiv)) (by decide)
    · refine large_prime_qr_master (K := 48) (N_hi := 160000000) (prod0 := 2) (mult_base := 4) (key_extra := 2)
        [3, 7, 11, 13, 17, 19, 23] [29, 31, 37, 41, 43, 47]
        (D_mod25_48.filter (fun d => d % 2 == 1)) (fun _ => 1)
        (by omega) hNhi.le (fun heq => by subst heq; exact ⟨6400000, by norm_num⟩) hb
        (by decide) (by decide) h2b (by decide) (by decide) (by decide)
        (by decide) prime_chain_29 (fun q hq hqb hqn2 hnot _ => by
          have hchk : ∀ n : Fin 29, n.val.Prime → n.val ∈ ([2, 5, 3, 7, 11, 13, 17, 19, 23] : List ℕ) := by decide +kernel
          exact prime_cover_helper _ hq (fun hm => by
            rcases List.mem_cons.mp hm with rfl | hm1
            · exact hqn2 (by decide)
            · rcases List.mem_cons.mp hm1 with rfl | hr
              · exact h5b hqb
              · exact hnot hr) hchk)
        (by decide) (D_mod25_48_nd.filter _) (by simp [h4b] <;> decide +kernel) cert_ib_even2_160M S (hK ▸ hS')
        (fun a ha p hp hbig hpd => by
          have h := hDmem_base 48 hK (Or.inr rfl) a ha p hp (hK ▸ hbig) hpd
          exact List.mem_filter.mpr ⟨(mem_D_mod25_of_div (Or.inr rfl) h.1 h.2.1 h.2.2.1 h.2.2.2.1).2 rfl, by simp [h.2.2.2.2.1]⟩)
        (fun d hd T p hT hdiv => hfib_base 48 hK (by decide) d (by
          have := (List.mem_filter.mp (List.mem_filter.mp hd).1).2; simp at this; exact this.1.2) T p
          (fun a ha => ⟨(hT a ha).1, (hT a ha).2.1, hK ▸ (hT a ha).2.2⟩) hdiv)

private lemma large_mod25_div3_impl {N K b : ℕ} (S : Finset ℕ) (hNlo : 5000000 < N) (hNhi : N < 160000000)
    (hb : b ∈ Icc 1 N) (h2b : ¬ 2 ∣ b) (h3b : 3 ∣ b) (h5b : ¬ 5 ∣ b)
    (hS : ∀ a ∈ S, a ∈ Icc 1 N ∧ (a * b + 1) % 25 = 2 ∧
      (∃ p, p.Prime ∧ N < K * p ∧ p * p ∣ a * b + 1) ∧
      (∀ q, q.Prime → K * q ≤ N → ¬ q * q ∣ a * b + 1)) :
    (N ≤ 10000000 → K = 40 → S.card ≤ 4928) ∧
    (N ≤ 40000000 → K = 40 → S.card ≤ 10112) ∧
    (K = 48 → S.card ≤ 28288) := by
  have hb_pos : 0 < b := (Finset.mem_Icc.mp hb).1
  have hb_le : b ≤ N := (Finset.mem_Icc.mp hb).2
  have h4b : ¬ 4 ∣ b := fun h => h2b (dvd_trans ⟨2, rfl⟩ h)
  have hS' : ∀ a ∈ S, a ∈ Icc 1 N ∧ (∃ p, p.Prime ∧ N < K * p ∧ p * p ∣ b * a + 1) ∧
      (∀ q, q.Prime → K * q ≤ N → ¬ q * q ∣ b * a + 1) := fun a ha => by
    have ⟨h1, _, h3, h4⟩ := hS a ha; simpa [mul_comm b a] using And.intro h1 (And.intro h3 h4)
  have hDmem_base : ∀ (K0 : ℕ), K = K0 → (K0 = 40 ∨ K0 = 48) →
      ∀ a ∈ S, ∀ p : ℕ, p.Prime → N < K * p → p * p ∣ b * a + 1 →
      1 ≤ (b * a + 1) / (p * p) ∧ (b * a + 1) / (p * p) ≤ K0 * K0 ∧
      Squarefree ((b * a + 1) / (p * p)) ∧ (((b * a + 1) / (p * p)) * p ^ 2) % 25 = 2 ∧
      ((b * a + 1) / (p * p)) % 3 = 1 := by
    intro K0 hKeq hK4048 a ha p _ hbig hpd
    have hdiv := div_sqfree_and_bound (by rcases hK4048 with rfl | rfl <;> omega)
      (Finset.mem_Icc.mp (hS a ha).1).2 hb_le (hKeq ▸ hbig) hpd (by simpa [hKeq, mul_comm b a] using (hS a ha).2.2.2)
    have hqr3 := isQRBool_of_eq Nat.prime_three h3b hdiv.2.2.2
    have hqr3' : ((b * a + 1) / (p * p)) % 3 ≠ 0 ∧ (((b * a + 1) / (p * p)) % 3) ^ 1 % 3 = 1 := by
      simpa [isQRBool] using hqr3
    have hd3 : ((b * a + 1) / (p * p)) % 3 = 1 := by
      have h2 := hqr3'.2; rwa [pow_one, Nat.mod_mod] at h2
    exact ⟨hdiv.1, hdiv.2.1, hdiv.2.2.1, by rw [hdiv.2.2.2, mul_comm b a]; exact (hS a ha).2.1, hd3⟩
  have hfib_base : ∀ (K0 : ℕ), K = K0 → K0 ≤ 48 → ∀ d, (d % 5 = 2 ∨ d % 5 = 3) →
      ∀ (T : Finset ℕ) (p : ℕ → ℕ),
      (∀ a ∈ T, a ∈ S ∧ d * (p a) ^ 2 = b * a + 1 ∧ N < K * p a) →
      (∀ x ∈ T, ∀ y ∈ T, (b : ℤ) ∣ 2 * ((p y : ℤ) - (p x : ℤ))) → T.card ≤ 2 * 1 := by
    intro K0 hKeq hK48 d hd5 T p hT hdiv
    simpa using fibre_mod25_le_two hb_pos hK48 (by omega) h5b T p
      (fun a ha => (Finset.mem_Icc.mp (hS a (hT a ha).1).1).2)
      (fun a ha => (hT a ha).2.1)
      (fun a ha => by rw [mul_comm b a]; exact (hS a (hT a ha).1).2.1)
      (fun a ha => hKeq ▸ (hT a ha).2.2) hdiv
  refine ⟨fun h10 hK => ?_, fun h40 hK => ?_, fun hK => ?_⟩
  · refine large_prime_qr_master (K := 40) (N_hi := 10000000) (prod0 := 3) (mult_base := 4) (key_extra := 2)
      [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47] [53, 59, 61, 67]
      (D_mod25_40.filter (fun d => d % 3 == 1)) (fun _ => 1)
      (by omega) h10 (fun heq => by subst heq; exact ⟨400000, by norm_num⟩) hb
      (by decide) (by decide) h3b (by decide) (by decide) (by decide)
      (by decide) prime_chain_53 (fun q hq hqb hqn3 hnot _ => by
        have hchk : ∀ n : Fin 53, n.val.Prime → n.val ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47] : List ℕ) := by decide +kernel
        exact prime_cover_helper _ hq (fun hm => by
          rcases List.mem_cons.mp hm with rfl | hm1
          · exact h2b hqb
          · rcases List.mem_cons.mp hm1 with rfl | hm2
            · exact hqn3 (dvd_refl 3)
            · rcases List.mem_cons.mp hm2 with rfl | hr
              · exact h5b hqb
              · exact hnot hr) hchk)
      (by decide) (D_mod25_40_nd.filter _) (by simp [h4b] <;> decide +kernel) cert_ib_div3_10M S (hK ▸ hS')
      (fun a ha p hp hbig hpd => by
        have h := hDmem_base 40 hK (Or.inl rfl) a ha p hp (hK ▸ hbig) hpd
        exact List.mem_filter.mpr ⟨(mem_D_mod25_of_div (Or.inl rfl) h.1 h.2.1 h.2.2.1 h.2.2.2.1).1 rfl, by simp [h.2.2.2.2]⟩)
      (fun d hd T p hT hdiv => hfib_base 40 hK (by decide) d (by
        have := (List.mem_filter.mp (List.mem_filter.mp hd).1).2; simp at this; exact this.1.2) T p
        (fun a ha => ⟨(hT a ha).1, (hT a ha).2.1, hK ▸ (hT a ha).2.2⟩) hdiv)
  · refine large_prime_qr_master (K := 40) (N_hi := 40000000) (prod0 := 3) (mult_base := 4) (key_extra := 2)
      [7, 11, 13, 17, 19, 23, 29, 31] [37, 41, 43, 47, 53]
      (D_mod25_40.filter (fun d => d % 3 == 1)) (fun _ => 1)
      (by omega) h40 (fun heq => by subst heq; exact ⟨1600000, by norm_num⟩) hb
      (by decide) (by decide) h3b (by decide) (by decide) (by decide)
      (by decide) prime_chain_37 (fun q hq hqb hqn3 hnot _ => by
        have hchk : ∀ n : Fin 37, n.val.Prime → n.val ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ) := by decide +kernel
        exact prime_cover_helper _ hq (fun hm => by
          rcases List.mem_cons.mp hm with rfl | hm1
          · exact h2b hqb
          · rcases List.mem_cons.mp hm1 with rfl | hm2
            · exact hqn3 (dvd_refl 3)
            · rcases List.mem_cons.mp hm2 with rfl | hr
              · exact h5b hqb
              · exact hnot hr) hchk)
      (by decide) (D_mod25_40_nd.filter _) (by simp [h4b] <;> decide +kernel) cert_ib_div3_40M S (hK ▸ hS')
      (fun a ha p hp hbig hpd => by
        have h := hDmem_base 40 hK (Or.inl rfl) a ha p hp (hK ▸ hbig) hpd
        exact List.mem_filter.mpr ⟨(mem_D_mod25_of_div (Or.inl rfl) h.1 h.2.1 h.2.2.1 h.2.2.2.1).1 rfl, by simp [h.2.2.2.2]⟩)
      (fun d hd T p hT hdiv => hfib_base 40 hK (by decide) d (by
        have := (List.mem_filter.mp (List.mem_filter.mp hd).1).2; simp at this; exact this.1.2) T p
        (fun a ha => ⟨(hT a ha).1, (hT a ha).2.1, hK ▸ (hT a ha).2.2⟩) hdiv)
  · refine large_prime_qr_master (K := 48) (N_hi := 160000000) (prod0 := 3) (mult_base := 4) (key_extra := 2)
      [7, 11, 13, 17, 19, 23] [29, 31, 37, 41, 43, 47]
      (D_mod25_48.filter (fun d => d % 3 == 1)) (fun _ => 1)
      (by omega) hNhi.le (fun heq => by subst heq; exact ⟨6400000, by norm_num⟩) hb
      (by decide) (by decide) h3b (by decide) (by decide) (by decide)
      (by decide) prime_chain_29 (fun q hq hqb hqn3 hnot _ => by
        have hchk : ∀ n : Fin 29, n.val.Prime → n.val ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23] : List ℕ) := by decide +kernel
        exact prime_cover_helper _ hq (fun hm => by
          rcases List.mem_cons.mp hm with rfl | hm1
          · exact h2b hqb
          · rcases List.mem_cons.mp hm1 with rfl | hm2
            · exact hqn3 (dvd_refl 3)
            · rcases List.mem_cons.mp hm2 with rfl | hr
              · exact h5b hqb
              · exact hnot hr) hchk)
      (by decide) (D_mod25_48_nd.filter _) (by simp [h4b] <;> decide +kernel) cert_ib_div3_160M S (hK ▸ hS')
      (fun a ha p hp hbig hpd => by
        have h := hDmem_base 48 hK (Or.inr rfl) a ha p hp (hK ▸ hbig) hpd
        exact List.mem_filter.mpr ⟨(mem_D_mod25_of_div (Or.inr rfl) h.1 h.2.1 h.2.2.1 h.2.2.2.1).2 rfl, by simp [h.2.2.2.2]⟩)
      (fun d hd T p hT hdiv => hfib_base 48 hK (by decide) d (by
        have := (List.mem_filter.mp (List.mem_filter.mp hd).1).2; simp at this; exact this.1.2) T p
        (fun a ha => ⟨(hT a ha).1, (hT a ha).2.1, hK ▸ (hT a ha).2.2⟩) hdiv)

private lemma large_any_odd_impl {N K b : ℕ} (S : Finset ℕ) (hNlo : 5000000 < N) (hNhi : N < 160000000)
    (hb : b ∈ Icc 1 N) (h2b : ¬ 2 ∣ b)
    (hS : ∀ a ∈ S, a ∈ Icc 1 N ∧
      (∃ p, p.Prime ∧ N < K * p ∧ p * p ∣ a * b + 1) ∧
      (∀ q, q.Prime → K * q ≤ N → ¬ q * q ∣ a * b + 1)) :
    (N ≤ 10000000 → K = 40 → S.card ≤ 8240) ∧
    (N ≤ 40000000 → K = 40 → S.card ≤ 16480) ∧
    (K = 48 → S.card ≤ 46944) := by
  have hb_pos : 0 < b := (Finset.mem_Icc.mp hb).1
  have hb_le : b ≤ N := (Finset.mem_Icc.mp hb).2
  have h4b : ¬ 4 ∣ b := fun h => h2b (dvd_trans ⟨2, rfl⟩ h)
  have hS' : ∀ a ∈ S, a ∈ Icc 1 N ∧ (∃ p, p.Prime ∧ N < K * p ∧ p * p ∣ b * a + 1) ∧
      (∀ q, q.Prime → K * q ≤ N → ¬ q * q ∣ b * a + 1) := fun a ha => by
    have ⟨h1, h3, h4⟩ := hS a ha; simpa [mul_comm b a] using And.intro h1 (And.intro h3 h4)
  refine ⟨fun h10 hK => ?_, fun h40 hK => ?_, fun hK => ?_⟩
  · refine large_prime_qr_master (K := 40) (N_hi := 10000000) (prod0 := 1) (mult_base := 1) (key_extra := 1)
      [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47] [53, 59, 61, 67]
      D_sqf_40 (fun d => 1 + 40 / (2 * d))
      (by omega) h10 (fun heq => by subst heq; exact ⟨400000, by norm_num⟩) hb
      (by decide) (by decide) (one_dvd b) (by decide) (by decide) (by decide)
      (by decide) prime_chain_53 (fun q hq hqb _ hnot _ => by
        have hchk : ∀ n : Fin 53, n.val.Prime → n.val ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47] : List ℕ) := by decide +kernel
        exact prime_cover_helper _ hq (fun hm => by
          rcases List.mem_cons.mp hm with rfl | hr
          · exact h2b hqb
          · exact hnot hr) hchk)
      (by decide) D_sqf_40_nd (by simp [h4b] <;> decide +kernel) cert_gen_odd_10M S (hK ▸ hS')
      (fun a ha p _ hbig hpd => by
        have hdiv := div_sqfree_and_bound (K := 40) (by omega) (Finset.mem_Icc.mp (hS a ha).1).2 hb_le hbig hpd
          (by simpa [hK, mul_comm b a] using (hS a ha).2.2)
        exact (mem_D_sqf_of_div (Or.inl rfl) hdiv.1 hdiv.2.1 hdiv.2.2.1).1 rfl)
      (fun d hd T p hT hdiv => by
        have hd1 : 0 < d := by have := (List.mem_filter.mp hd).2; simp at this; omega
        simpa using fibre_odd_le (by omega) hb_pos hd1 h2b T p
          (fun a ha => (Finset.mem_Icc.mp (hS a (hT a ha).1).1).2)
          (fun a ha => (hT a ha).2.1) (fun a ha => (hT a ha).2.2) hdiv)
  · refine large_prime_qr_master (K := 40) (N_hi := 40000000) (prod0 := 1) (mult_base := 1) (key_extra := 1)
      [3, 5, 7, 11, 13, 17, 19, 23, 29, 31] [37, 41, 43, 47, 53]
      D_sqf_40 (fun d => 1 + 40 / (2 * d))
      (by omega) h40 (fun heq => by subst heq; exact ⟨1600000, by norm_num⟩) hb
      (by decide) (by decide) (one_dvd b) (by decide) (by decide) (by decide)
      (by decide) prime_chain_37 (fun q hq hqb _ hnot _ => by
        have hchk : ∀ n : Fin 37, n.val.Prime → n.val ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ) := by decide +kernel
        exact prime_cover_helper _ hq (fun hm => by
          rcases List.mem_cons.mp hm with rfl | hr
          · exact h2b hqb
          · exact hnot hr) hchk)
      (by decide) D_sqf_40_nd (by simp [h4b] <;> decide +kernel) cert_gen_odd_40M S (hK ▸ hS')
      (fun a ha p _ hbig hpd => by
        have hdiv := div_sqfree_and_bound (K := 40) (by omega) (Finset.mem_Icc.mp (hS a ha).1).2 hb_le hbig hpd
          (by simpa [hK, mul_comm b a] using (hS a ha).2.2)
        exact (mem_D_sqf_of_div (Or.inl rfl) hdiv.1 hdiv.2.1 hdiv.2.2.1).1 rfl)
      (fun d hd T p hT hdiv => by
        have hd1 : 0 < d := by have := (List.mem_filter.mp hd).2; simp at this; omega
        simpa using fibre_odd_le (by omega) hb_pos hd1 h2b T p
          (fun a ha => (Finset.mem_Icc.mp (hS a (hT a ha).1).1).2)
          (fun a ha => (hT a ha).2.1) (fun a ha => (hT a ha).2.2) hdiv)
  · refine large_prime_qr_master (K := 48) (N_hi := 160000000) (prod0 := 1) (mult_base := 1) (key_extra := 1)
      [3, 5, 7, 11, 13, 17, 19, 23] [29, 31, 37, 41, 43, 47]
      D_sqf_48 (fun d => 1 + 48 / (2 * d))
      (by omega) hNhi.le (fun heq => by subst heq; exact ⟨6400000, by norm_num⟩) hb
      (by decide) (by decide) (one_dvd b) (by decide) (by decide) (by decide)
      (by decide) prime_chain_29 (fun q hq hqb _ hnot _ => by
        have hchk : ∀ n : Fin 29, n.val.Prime → n.val ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23] : List ℕ) := by decide +kernel
        exact prime_cover_helper _ hq (fun hm => by
          rcases List.mem_cons.mp hm with rfl | hr
          · exact h2b hqb
          · exact hnot hr) hchk)
      (by decide) D_sqf_48_nd (by simp [h4b] <;> decide +kernel) cert_gen_odd_160M S (hK ▸ hS')
      (fun a ha p _ hbig hpd => by
        have hdiv := div_sqfree_and_bound (K := 48) (by omega) (Finset.mem_Icc.mp (hS a ha).1).2 hb_le hbig hpd
          (by simpa [hK, mul_comm b a] using (hS a ha).2.2)
        exact (mem_D_sqf_of_div (Or.inr rfl) hdiv.1 hdiv.2.1 hdiv.2.2.1).2 rfl)
      (fun d hd T p hT hdiv => by
        have hd1 : 0 < d := by have := (List.mem_filter.mp hd).2; simp at this; omega
        simpa using fibre_odd_le (by omega) hb_pos hd1 h2b T p
          (fun a ha => (Finset.mem_Icc.mp (hS a (hT a ha).1).1).2)
          (fun a ha => (hT a ha).2.1) (fun a ha => (hT a ha).2.2) hdiv)

private lemma large_any_even_impl {N K b : ℕ} (S : Finset ℕ) (hNlo : 5000000 < N) (hNhi : N < 160000000)
    (hb : b ∈ Icc 1 N) (h2b : 2 ∣ b)
    (hS : ∀ a ∈ S, a ∈ Icc 1 N ∧
      (∃ p, p.Prime ∧ N < K * p ∧ p * p ∣ a * b + 1) ∧
      (∀ q, q.Prime → K * q ≤ N → ¬ q * q ∣ a * b + 1)) :
    (N ≤ 10000000 → K = 40 → S.card ≤ 12416) ∧
    (N ≤ 40000000 → K = 40 → S.card ≤ 24320) ∧
    (K = 48 → S.card ≤ 66496) := by
  have hb_pos : 0 < b := (Finset.mem_Icc.mp hb).1
  have hb_le : b ≤ N := (Finset.mem_Icc.mp hb).2
  have hS' : ∀ a ∈ S, a ∈ Icc 1 N ∧ (∃ p, p.Prime ∧ N < K * p ∧ p * p ∣ b * a + 1) ∧
      (∀ q, q.Prime → K * q ≤ N → ¬ q * q ∣ b * a + 1) := fun a ha => by
    have ⟨h1, h3, h4⟩ := hS a ha; simpa [mul_comm b a] using And.intro h1 (And.intro h3 h4)
  have hDmem_base : ∀ (K0 : ℕ), K = K0 → (K0 = 40 ∨ K0 = 48) →
      ∀ a ∈ S, ∀ p : ℕ, p.Prime → N < K * p → p * p ∣ b * a + 1 →
      1 ≤ (b * a + 1) / (p * p) ∧ (b * a + 1) / (p * p) ≤ K0 * K0 ∧
      Squarefree ((b * a + 1) / (p * p)) ∧
      ((b * a + 1) / (p * p)) % 2 = 1 ∧ (4 ∣ b → ((b * a + 1) / (p * p)) % 4 = 1) := by
    intro K0 hKeq hK4048 a ha p hp hbig hpd
    have hdiv := div_sqfree_and_bound (by rcases hK4048 with rfl | rfl <;> omega)
      (Finset.mem_Icc.mp (hS a ha).1).2 hb_le (hKeq ▸ hbig) hpd (by simpa [hKeq, mul_comm b a] using (hS a ha).2.2)
    have hqr2 := isQRBool_of_eq Nat.prime_two h2b hdiv.2.2.2
    simp only [isQRBool, beq_self_eq_true, ↓reduceIte, beq_iff_eq] at hqr2
    have hp2 : 2 < p := by subst hKeq; rcases hK4048 with rfl | rfl <;> omega
    exact ⟨hdiv.1, hdiv.2.1, hdiv.2.2.1, hqr2, fun h4 => div_mod4_eq_one_of_four_dvd h4 hp hp2 hdiv.2.2.2⟩
  refine ⟨fun h10 hK => ?_, fun h40 hK => ?_, fun hK => ?_⟩
  · by_cases h4b : 4 ∣ b
    · refine large_prime_qr_master (K := 40) (N_hi := 10000000) (prod0 := 4) (mult_base := 4) (key_extra := 1)
        [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47] [53, 59, 61, 67]
        (D_sqf_40.filter (fun d => d % 4 == 1)) (fun d => 1 + 40 / d)
        (by omega) h10 (fun heq => by subst heq; exact ⟨400000, by norm_num⟩) hb
        (by decide) (by decide) h4b (by decide) (by decide) (by decide)
        (by decide) prime_chain_53 (fun q hq _ hqn4 hnot _ => by
          have hchk : ∀ n : Fin 53, n.val.Prime → n.val ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47] : List ℕ) := by decide +kernel
          exact prime_cover_helper _ hq (fun hm => by
            rcases List.mem_cons.mp hm with rfl | hr
            · exact hqn4 (by decide)
            · exact hnot hr) hchk)
        (by decide) (D_sqf_40_nd.filter _) (by simp [h4b] <;> decide +kernel) cert_gen_even4_10M S (hK ▸ hS')
        (fun a ha p hp hbig hpd => by
          have h := hDmem_base 40 hK (Or.inl rfl) a ha p hp (hK ▸ hbig) hpd
          exact List.mem_filter.mpr ⟨(mem_D_sqf_of_div (Or.inl rfl) h.1 h.2.1 h.2.2.1).1 rfl, by simp [h.2.2.2.2 h4b]⟩)
        (fun d hd T p hT hdiv => by
          have hd1 : 0 < d := by have := (List.mem_filter.mp (List.mem_filter.mp hd).1).2; simp at this; omega
          simpa using fibre_even_le (by omega) hb_pos hd1 h2b T p
            (fun a ha => (Finset.mem_Icc.mp (hS a (hT a ha).1).1).2)
            (fun a ha => (hT a ha).2.1) (fun a ha => (hT a ha).2.2) hdiv)
    · refine le_trans (large_prime_qr_master (K := 40) (N_hi := 10000000) (prod0 := 2) (mult_base := 2) (key_extra := 1)
        [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47] [53, 59, 61, 67]
        (D_sqf_40.filter (fun d => d % 2 == 1)) (fun d => 1 + 40 / d)
        (by omega) h10 (fun heq => by subst heq; exact ⟨400000, by norm_num⟩) hb
        (by decide) (by decide) h2b (by decide) (by decide) (by decide)
        (by decide) prime_chain_53 (fun q hq _ hqn2 hnot _ => by
          have hchk : ∀ n : Fin 53, n.val.Prime → n.val ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47] : List ℕ) := by decide +kernel
          exact prime_cover_helper _ hq (fun hm => by
            rcases List.mem_cons.mp hm with rfl | hr
            · exact hqn2 (by decide)
            · exact hnot hr) hchk)
        (by decide) (D_sqf_40_nd.filter _) (by simp [h4b] <;> decide +kernel) cert_gen_even2_10M S (hK ▸ hS')
        (fun a ha p hp hbig hpd => by
          have h := hDmem_base 40 hK (Or.inl rfl) a ha p hp (hK ▸ hbig) hpd
          exact List.mem_filter.mpr ⟨(mem_D_sqf_of_div (Or.inl rfl) h.1 h.2.1 h.2.2.1).1 rfl, by simp [h.2.2.2.1]⟩)
        (fun d hd T p hT hdiv => by
          have hd1 : 0 < d := by have := (List.mem_filter.mp (List.mem_filter.mp hd).1).2; simp at this; omega
          simpa using fibre_even_le (by omega) hb_pos hd1 h2b T p
            (fun a ha => (Finset.mem_Icc.mp (hS a (hT a ha).1).1).2)
            (fun a ha => (hT a ha).2.1) (fun a ha => (hT a ha).2.2) hdiv)) (by decide)
  · by_cases h4b : 4 ∣ b
    · refine large_prime_qr_master (K := 40) (N_hi := 40000000) (prod0 := 4) (mult_base := 4) (key_extra := 1)
        [3, 5, 7, 11, 13, 17, 19, 23, 29, 31] [37, 41, 43, 47, 53]
        (D_sqf_40.filter (fun d => d % 4 == 1)) (fun d => 1 + 40 / d)
        (by omega) h40 (fun heq => by subst heq; exact ⟨1600000, by norm_num⟩) hb
        (by decide) (by decide) h4b (by decide) (by decide) (by decide)
        (by decide) prime_chain_37 (fun q hq _ hqn4 hnot _ => by
          have hchk : ∀ n : Fin 37, n.val.Prime → n.val ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ) := by decide +kernel
          exact prime_cover_helper _ hq (fun hm => by
            rcases List.mem_cons.mp hm with rfl | hr
            · exact hqn4 (by decide)
            · exact hnot hr) hchk)
        (by decide) (D_sqf_40_nd.filter _) (by simp [h4b] <;> decide +kernel) cert_gen_even4_40M S (hK ▸ hS')
        (fun a ha p hp hbig hpd => by
          have h := hDmem_base 40 hK (Or.inl rfl) a ha p hp (hK ▸ hbig) hpd
          exact List.mem_filter.mpr ⟨(mem_D_sqf_of_div (Or.inl rfl) h.1 h.2.1 h.2.2.1).1 rfl, by simp [h.2.2.2.2 h4b]⟩)
        (fun d hd T p hT hdiv => by
          have hd1 : 0 < d := by have := (List.mem_filter.mp (List.mem_filter.mp hd).1).2; simp at this; omega
          simpa using fibre_even_le (by omega) hb_pos hd1 h2b T p
            (fun a ha => (Finset.mem_Icc.mp (hS a (hT a ha).1).1).2)
            (fun a ha => (hT a ha).2.1) (fun a ha => (hT a ha).2.2) hdiv)
    · refine le_trans (large_prime_qr_master (K := 40) (N_hi := 40000000) (prod0 := 2) (mult_base := 2) (key_extra := 1)
        [3, 5, 7, 11, 13, 17, 19, 23, 29, 31] [37, 41, 43, 47, 53]
        (D_sqf_40.filter (fun d => d % 2 == 1)) (fun d => 1 + 40 / d)
        (by omega) h40 (fun heq => by subst heq; exact ⟨1600000, by norm_num⟩) hb
        (by decide) (by decide) h2b (by decide) (by decide) (by decide)
        (by decide) prime_chain_37 (fun q hq _ hqn2 hnot _ => by
          have hchk : ∀ n : Fin 37, n.val.Prime → n.val ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31] : List ℕ) := by decide +kernel
          exact prime_cover_helper _ hq (fun hm => by
            rcases List.mem_cons.mp hm with rfl | hr
            · exact hqn2 (by decide)
            · exact hnot hr) hchk)
        (by decide) (D_sqf_40_nd.filter _) (by simp [h4b] <;> decide +kernel) cert_gen_even2_40M S (hK ▸ hS')
        (fun a ha p hp hbig hpd => by
          have h := hDmem_base 40 hK (Or.inl rfl) a ha p hp (hK ▸ hbig) hpd
          exact List.mem_filter.mpr ⟨(mem_D_sqf_of_div (Or.inl rfl) h.1 h.2.1 h.2.2.1).1 rfl, by simp [h.2.2.2.1]⟩)
        (fun d hd T p hT hdiv => by
          have hd1 : 0 < d := by have := (List.mem_filter.mp (List.mem_filter.mp hd).1).2; simp at this; omega
          simpa using fibre_even_le (by omega) hb_pos hd1 h2b T p
            (fun a ha => (Finset.mem_Icc.mp (hS a (hT a ha).1).1).2)
            (fun a ha => (hT a ha).2.1) (fun a ha => (hT a ha).2.2) hdiv)) (by decide)
  · by_cases h4b : 4 ∣ b
    · refine le_trans (large_prime_qr_master (K := 48) (N_hi := 160000000) (prod0 := 4) (mult_base := 4) (key_extra := 1)
        [3, 5, 7, 11, 13, 17, 19, 23] [29, 31, 37, 41, 43, 47]
        (D_sqf_48.filter (fun d => d % 4 == 1)) (fun d => 1 + 48 / d)
        (by omega) hNhi.le (fun heq => by subst heq; exact ⟨6400000, by norm_num⟩) hb
        (by decide) (by decide) h4b (by decide) (by decide) (by decide)
        (by decide) prime_chain_29 (fun q hq _ hqn4 hnot _ => by
          have hchk : ∀ n : Fin 29, n.val.Prime → n.val ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23] : List ℕ) := by decide +kernel
          exact prime_cover_helper _ hq (fun hm => by
            rcases List.mem_cons.mp hm with rfl | hr
            · exact hqn4 (by decide)
            · exact hnot hr) hchk)
        (by decide) (D_sqf_48_nd.filter _) (by simp [h4b] <;> decide +kernel) cert_gen_even4_160M S (hK ▸ hS')
        (fun a ha p hp hbig hpd => by
          have h := hDmem_base 48 hK (Or.inr rfl) a ha p hp (hK ▸ hbig) hpd
          exact List.mem_filter.mpr ⟨(mem_D_sqf_of_div (Or.inr rfl) h.1 h.2.1 h.2.2.1).2 rfl, by simp [h.2.2.2.2 h4b]⟩)
        (fun d hd T p hT hdiv => by
          have hd1 : 0 < d := by have := (List.mem_filter.mp (List.mem_filter.mp hd).1).2; simp at this; omega
          simpa using fibre_even_le (by omega) hb_pos hd1 h2b T p
            (fun a ha => (Finset.mem_Icc.mp (hS a (hT a ha).1).1).2)
            (fun a ha => (hT a ha).2.1) (fun a ha => (hT a ha).2.2) hdiv)) (by decide)
    · refine large_prime_qr_master (K := 48) (N_hi := 160000000) (prod0 := 2) (mult_base := 2) (key_extra := 1)
        [3, 5, 7, 11, 13, 17, 19, 23] [29, 31, 37, 41, 43, 47]
        (D_sqf_48.filter (fun d => d % 2 == 1)) (fun d => 1 + 48 / d)
        (by omega) hNhi.le (fun heq => by subst heq; exact ⟨6400000, by norm_num⟩) hb
        (by decide) (by decide) h2b (by decide) (by decide) (by decide)
        (by decide) prime_chain_29 (fun q hq _ hqn2 hnot _ => by
          have hchk : ∀ n : Fin 29, n.val.Prime → n.val ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23] : List ℕ) := by decide +kernel
          exact prime_cover_helper _ hq (fun hm => by
            rcases List.mem_cons.mp hm with rfl | hr
            · exact hqn2 (by decide)
            · exact hnot hr) hchk)
        (by decide) (D_sqf_48_nd.filter _) (by simp [h4b] <;> decide +kernel) cert_gen_even2_160M S (hK ▸ hS')
        (fun a ha p hp hbig hpd => by
          have h := hDmem_base 48 hK (Or.inr rfl) a ha p hp (hK ▸ hbig) hpd
          exact List.mem_filter.mpr ⟨(mem_D_sqf_of_div (Or.inr rfl) h.1 h.2.1 h.2.2.1).2 rfl, by simp [h.2.2.2.1]⟩)
        (fun d hd T p hT hdiv => by
          have hd1 : 0 < d := by have := (List.mem_filter.mp (List.mem_filter.mp hd).1).2; simp at this; omega
          simpa using fibre_even_le (by omega) hb_pos hd1 h2b T p
            (fun a ha => (Finset.mem_Icc.mp (hS a (hT a ha).1).1).2)
            (fun a ha => (hT a ha).2.1) (fun a ha => (hT a ha).2.2) hdiv)
end OMA.P_Erdos848_R1_H2_R1_H1
end Middle848

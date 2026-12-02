import MiddleResidues848

namespace Middle848

open scoped BigOperators Finset Nat.Prime
namespace OMA.P_Erdos848_R1_H2_R1_H1
open Finset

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

def checkQRTree (N_hi : ℕ) (tailList : List ℕ) (w : ℕ → ℕ) (mult bound : ℕ) :
    List ℕ → ℕ → ℕ → List ℕ → Bool
  | [], prod, k_cnt, D =>
    let t := maxTailOfList tailList (N_hi / prod)
    decide (mult * 2 ^ (k_cnt + t) * (D.map w).sum ≤ bound)
  | q :: qs, prod, k_cnt, D =>
    checkQRTree N_hi tailList w mult bound qs prod k_cnt D &&
    (if prod * q < N_hi then
      checkQRTree N_hi tailList w mult bound qs (prod * q) (k_cnt + 1) (D.filter (isQRBool q))
    else true)

lemma qrTree_sound (N_hi : ℕ) (tailList : List ℕ) (w : ℕ → ℕ) (mult bound : ℕ)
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

lemma diag_single_root_of_gt_sqrt {N p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hgt : 2 * N < p * p) :
    ((Finset.Icc 1 N).filter (fun a => p * p ∣ a * a + 1)).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro a ha b hb
  have haI := Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1
  have hbI := Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1
  have had := (Finset.mem_filter.mp ha).2
  have hbd := (Finset.mem_filter.mp hb).2
  by_contra hne
  suffices ∀ x y, 1 ≤ x → x < y → y ≤ N → p * p ∣ x * x + 1 → p * p ∣ y * y + 1 → False by
    rcases lt_or_gt_of_ne hne with h | h
    · exact this a b haI.1 h hbI.2 had hbd
    · exact this b a hbI.1 h haI.2 hbd had
  intro x y hx hxy hy hxd hyd
  have hsub : p * p ∣ (y - x) * (y + x) := by
    have hxy2 : x * x + 1 ≤ y * y + 1 := by nlinarith
    have heq : (y * y + 1) - (x * x + 1) = (y - x) * (y + x) := by
      zify [hxy.le, hxy2]; ring
    rw [← heq]
    exact Nat.dvd_sub hyd hxd
  have h1 : ¬ p * p ∣ y - x := fun h => by
    have := Nat.le_of_dvd (by omega) h; omega
  have h2 : ¬ p * p ∣ y + x := fun h => by
    have := Nat.le_of_dvd (by omega) h; omega
  have hp_sub : p ∣ y - x := by
    by_contra hns
    have hcop : Nat.Coprime (p * p) (y - x) := by
      rw [← pow_two]; exact ((Nat.Prime.coprime_iff_not_dvd hp).mpr hns).pow_left 2
    exact h2 (hcop.dvd_of_dvd_mul_left hsub)
  have hp_add : p ∣ y + x := by
    by_contra hna
    have hcop : Nat.Coprime (p * p) (y + x) := by
      rw [← pow_two]; exact ((Nat.Prime.coprime_iff_not_dvd hp).mpr hna).pow_left 2
    exact h1 (hcop.dvd_of_dvd_mul_right hsub)
  have hp2y : p ∣ 2 * y := by
    have : (y - x) + (y + x) = 2 * y := by omega
    rw [← this]; exact dvd_add hp_sub hp_add
  have hpy : p ∣ y := (hp.dvd_mul.mp hp2y).resolve_left (fun h => by
    rcases Nat.prime_two.eq_one_or_self_of_dvd p h with h1' | h2'
    · exact hp.ne_one h1'
    · exact hp2 h2')
  have hp1 : p ∣ 1 := (Nat.dvd_add_right (dvd_mul_of_dvd_left hpy y)).mp (dvd_trans (dvd_mul_left p p) hyd)
  exact hp.one_lt.ne' (Nat.dvd_one.mp hp1)

lemma diagonal_gap {d a b p q : ℕ} (hp : 2 ≤ p) (hlt : p < q) (hle : q ≤ 2 * p)
    (ha : a * a + 1 = d * (p * p)) (hb : b * b + 1 = d * (q * q)) : False := by
  have hd : 1 ≤ d := by
    by_contra h0; push Not at h0
    have : d = 0 := by omega
    rw [this, zero_mul] at ha; omega
  have hd2 : 2 ≤ d := by
    by_contra hd1
    have : d = 1 := by omega
    rw [this, one_mul] at ha
    have : a < p := by nlinarith
    have : a + 1 ≤ p := by omega
    nlinarith
  have hab : a < b := by
    by_contra hba; push Not at hba
    have h1 : b * b ≤ a * a := Nat.mul_le_mul hba hba
    have h2 : p * p < q * q := Nat.mul_lt_mul'' hlt hlt
    nlinarith
  have hdiffZ : ((b : ℤ) * (p : ℤ) - (a : ℤ) * (q : ℤ)) * ((b : ℤ) * (p : ℤ) + (a : ℤ) * (q : ℤ)) =
      (q : ℤ) ^ 2 - (p : ℤ) ^ 2 := by
    have haZ : (a : ℤ) ^ 2 + 1 = (d : ℤ) * (p : ℤ) ^ 2 := by simp only [pow_two]; exact_mod_cast ha
    have hbZ : (b : ℤ) ^ 2 + 1 = (d : ℤ) * (q : ℤ) ^ 2 := by simp only [pow_two]; exact_mod_cast hb
    linear_combination (p : ℤ) ^ 2 * hbZ - (q : ℤ) ^ 2 * haZ
  have hpos_rhs : (0 : ℤ) < (q : ℤ) ^ 2 - (p : ℤ) ^ 2 := by nlinarith
  have hpos_sum : (0 : ℤ) < (b : ℤ) * (p : ℤ) + (a : ℤ) * (q : ℤ) := by
    have : 1 ≤ b := by omega
    nlinarith
  have hpos_sub : (1 : ℤ) ≤ (b : ℤ) * (p : ℤ) - (a : ℤ) * (q : ℤ) := by
    have hgt0 : (0 : ℤ) < (b : ℤ) * (p : ℤ) - (a : ℤ) * (q : ℤ) := by nlinarith
    omega
  have hsum_le : (b : ℤ) * (p : ℤ) + (a : ℤ) * (q : ℤ) ≤ (q : ℤ) ^ 2 - (p : ℤ) ^ 2 := by nlinarith
  have hap : p < a := by nlinarith
  have hbq : q < b := by nlinarith
  nlinarith

lemma sum_inv_sq_1mod4_le400_le (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ p % 4 = 1 ∧ 13 ≤ p ∧ p ≤ 400) :
    ∑ p ∈ P, (2 : ℝ) / (p : ℝ) ^ 2 ≤ 273 / 10000 := by
  have h1 : ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2 ≤ (13639021 : ℝ) / 1000000000 := by
    apply sum_inv_sq_list_nat_le (L := primes400.filter (fun p => p % 4 == 1 && 13 ≤ p))
    · decide +kernel
    · intro p hp
      have hchk : (primes400.filter (fun x => x % 4 == 1 && 13 ≤ x)).all (fun x => 0 < x) = true := by decide +kernel
      exact of_decide_eq_true (List.all_eq_true.mp hchk p hp)
    · decide +kernel
    · intro p hp
      have ⟨hpr, h4, h13, hle⟩ := hP p hp
      refine List.mem_filter.mpr ⟨prime_le_400_mem hpr hle, ?_⟩; simp [h4, h13]
  have heq : ∑ p ∈ P, (2 : ℝ) / (p : ℝ) ^ 2 = 2 * ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring
  rw [heq]; linarith

lemma sum_inv_sq_1mod4_37_400_le (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ p % 4 = 1 ∧ 37 ≤ p ∧ p ≤ 400) :
    ∑ p ∈ P, (2 : ℝ) / (p : ℝ) ^ 2 ≤ 62 / 10000 := by
  have h1 : ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2 ≤ (3072592 : ℝ) / 1000000000 := by
    apply sum_inv_sq_list_nat_le (L := primes400.filter (fun p => p % 4 == 1 && 37 ≤ p))
    · decide +kernel
    · intro p hp
      have hchk : (primes400.filter (fun x => x % 4 == 1 && 37 ≤ x)).all (fun x => 0 < x) = true := by decide +kernel
      exact of_decide_eq_true (List.all_eq_true.mp hchk p hp)
    · decide +kernel
    · intro p hp
      have ⟨hpr, h4, h37, hle⟩ := hP p hp
      refine List.mem_filter.mpr ⟨prime_le_400_mem hpr hle, ?_⟩; simp [h4, h37]
  have heq : ∑ p ∈ P, (2 : ℝ) / (p : ℝ) ^ 2 = 2 * ∑ p ∈ P, (1 : ℝ) / (p : ℝ) ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring
  rw [heq]; linarith

lemma pi4_400_le : ((Nat.primesLE 400).filter (fun p => p % 4 = 1 ∧ 13 ≤ p)).card ≤ 36 := by
  have hsub : (Nat.primesLE 400).filter (fun p => p % 4 = 1 ∧ 13 ≤ p) ⊆
      (primes400.filter (fun p => p % 4 == 1 && 13 ≤ p)).toFinset := fun p hp => by
    have ⟨hm, h4, h13⟩ := Finset.mem_filter.mp hp
    have ⟨hle, hpr⟩ := Nat.mem_primesLE.mp hm
    exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨prime_le_400_mem hpr hle, by simp [h4, h13]⟩)
  have hlen : (primes400.filter (fun p => p % 4 == 1 && 13 ≤ p)).length ≤ 36 := by decide +kernel
  exact ((Finset.card_le_card hsub).trans (List.toFinset_card_le _)).trans hlen

lemma pi4_37_400_le : ((Nat.primesLE 400).filter (fun p => p % 4 = 1 ∧ 37 ≤ p)).card ≤ 33 := by
  have hsub : (Nat.primesLE 400).filter (fun p => p % 4 = 1 ∧ 37 ≤ p) ⊆
      (primes400.filter (fun p => p % 4 == 1 && 37 ≤ p)).toFinset := fun p hp => by
    have ⟨hm, h4, h37⟩ := Finset.mem_filter.mp hp
    have ⟨hle, hpr⟩ := Nat.mem_primesLE.mp hm
    exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨prime_le_400_mem hpr hle, by simp [h4, h37]⟩)
  have hlen : (primes400.filter (fun p => p % 4 == 1 && 37 ≤ p)).length ≤ 33 := by decide +kernel
  exact ((Finset.card_le_card hsub).trans (List.toFinset_card_le _)).trans hlen

def D_mod25_40 : List ℕ :=
  (List.range 1601).filter (fun d => 1 ≤ d && (d % 5 == 2 || d % 5 == 3) && isSqfreeBool d)
def D_mod25_48 : List ℕ :=
  (List.range 2305).filter (fun d => 1 ≤ d && (d % 5 == 2 || d % 5 == 3) && isSqfreeBool d)
def D_sqf_40 : List ℕ :=
  (List.range 1601).filter (fun d => 1 ≤ d && isSqfreeBool d)
def D_sqf_48 : List ℕ :=
  (List.range 2305).filter (fun d => 1 ≤ d && isSqfreeBool d)

lemma cert_ib_cop_10M :
    checkQRTree 10000000 [53, 59, 61, 67] (fun _ => 1) 2 6528
      [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47] 1 0 D_mod25_40 = true := by decide +kernel

lemma cert_ib_cop_40M :
    checkQRTree 40000000 [37, 41, 43, 47, 53] (fun _ => 1) 2 13024
      [7, 11, 13, 17, 19, 23, 29, 31] 1 0 D_mod25_40 = true := by decide +kernel

lemma cert_ib_cop_160M :
    checkQRTree 160000000 [29, 31, 37, 41, 43, 47] (fun _ => 1) 2 37440
      [7, 11, 13, 17, 19, 23] 1 0 D_mod25_48 = true := by decide +kernel

lemma cert_ib_even2_10M :
    checkQRTree 10000000 [53, 59, 61, 67] (fun _ => 1) 4 8672
      [3, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47] 2 0 (D_mod25_40.filter (fun d => d % 2 == 1)) = true := by decide +kernel

lemma cert_ib_even4_10M :
    checkQRTree 10000000 [53, 59, 61, 67] (fun _ => 1) 8 8896
      [3, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47] 4 0 (D_mod25_40.filter (fun d => d % 4 == 1)) = true := by decide +kernel

lemma cert_ib_even2_40M :
    checkQRTree 40000000 [37, 41, 43, 47, 53] (fun _ => 1) 4 17344
      [3, 7, 11, 13, 17, 19, 23, 29, 31] 2 0 (D_mod25_40.filter (fun d => d % 2 == 1)) = true := by decide +kernel

lemma cert_ib_even4_40M :
    checkQRTree 40000000 [37, 41, 43, 47, 53] (fun _ => 1) 8 17792
      [3, 7, 11, 13, 17, 19, 23, 29, 31] 4 0 (D_mod25_40.filter (fun d => d % 4 == 1)) = true := by decide +kernel

lemma cert_ib_even2_160M :
    checkQRTree 160000000 [29, 31, 37, 41, 43, 47] (fun _ => 1) 4 49920
      [3, 7, 11, 13, 17, 19, 23] 2 0 (D_mod25_48.filter (fun d => d % 2 == 1)) = true := by decide +kernel

lemma cert_ib_even4_160M :
    checkQRTree 160000000 [29, 31, 37, 41, 43, 47] (fun _ => 1) 8 25344
      [3, 7, 11, 13, 17, 19, 23] 4 0 (D_mod25_48.filter (fun d => d % 4 == 1)) = true := by decide +kernel

lemma cert_ib_div3_10M :
    checkQRTree 10000000 [53, 59, 61, 67] (fun _ => 1) 4 4928
      [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47] 3 0 (D_mod25_40.filter (fun d => d % 3 == 1)) = true := by decide +kernel

lemma cert_ib_div3_40M :
    checkQRTree 40000000 [37, 41, 43, 47, 53] (fun _ => 1) 4 10112
      [7, 11, 13, 17, 19, 23, 29, 31] 3 0 (D_mod25_40.filter (fun d => d % 3 == 1)) = true := by decide +kernel

lemma cert_ib_div3_160M :
    checkQRTree 160000000 [29, 31, 37, 41, 43, 47] (fun _ => 1) 4 28288
      [7, 11, 13, 17, 19, 23] 3 0 (D_mod25_48.filter (fun d => d % 3 == 1)) = true := by decide +kernel

lemma cert_gen_odd_10M :
    checkQRTree 10000000 [53, 59, 61, 67] (fun d => 1 + 40 / (2 * d)) 1 8240
      [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47] 1 0 D_sqf_40 = true := by decide +kernel

lemma cert_gen_odd_40M :
    checkQRTree 40000000 [37, 41, 43, 47, 53] (fun d => 1 + 40 / (2 * d)) 1 16480
      [3, 5, 7, 11, 13, 17, 19, 23, 29, 31] 1 0 D_sqf_40 = true := by decide +kernel

lemma cert_gen_odd_160M :
    checkQRTree 160000000 [29, 31, 37, 41, 43, 47] (fun d => 1 + 48 / (2 * d)) 1 46944
      [3, 5, 7, 11, 13, 17, 19, 23] 1 0 D_sqf_48 = true := by decide +kernel

lemma cert_gen_even2_10M :
    checkQRTree 10000000 [53, 59, 61, 67] (fun d => 1 + 40 / d) 2 11840
      [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47] 2 0 (D_sqf_40.filter (fun d => d % 2 == 1)) = true := by decide +kernel

lemma cert_gen_even4_10M :
    checkQRTree 10000000 [53, 59, 61, 67] (fun d => 1 + 40 / d) 4 12416
      [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47] 4 0 (D_sqf_40.filter (fun d => d % 4 == 1)) = true := by decide +kernel

lemma cert_gen_even2_40M :
    checkQRTree 40000000 [37, 41, 43, 47, 53] (fun d => 1 + 40 / d) 2 23552
      [3, 5, 7, 11, 13, 17, 19, 23, 29, 31] 2 0 (D_sqf_40.filter (fun d => d % 2 == 1)) = true := by decide +kernel

lemma cert_gen_even4_40M :
    checkQRTree 40000000 [37, 41, 43, 47, 53] (fun d => 1 + 40 / d) 4 24320
      [3, 5, 7, 11, 13, 17, 19, 23, 29, 31] 4 0 (D_sqf_40.filter (fun d => d % 4 == 1)) = true := by decide +kernel

lemma cert_gen_even2_160M :
    checkQRTree 160000000 [29, 31, 37, 41, 43, 47] (fun d => 1 + 48 / d) 2 66496
      [3, 5, 7, 11, 13, 17, 19, 23] 2 0 (D_sqf_48.filter (fun d => d % 2 == 1)) = true := by decide +kernel

lemma cert_gen_even4_160M :
    checkQRTree 160000000 [29, 31, 37, 41, 43, 47] (fun d => 1 + 48 / d) 4 35200
      [3, 5, 7, 11, 13, 17, 19, 23] 4 0 (D_sqf_48.filter (fun d => d % 4 == 1)) = true := by decide +kernel

def diagBadPrimes120 : List ℕ :=
  [3, 7, 11, 19, 23, 31, 43, 47, 59, 67, 71, 79, 83, 103, 107]

def isDiagAdmissible120 (d : ℕ) : Bool :=
  2 ≤ d && d < 14400 && isSqfreeBool d && (d % 4 == 1 || d % 4 == 2) &&
  diagBadPrimes120.all (fun q => d % q != 0)

def diagBands120 (d : ℕ) : ℕ :=
  if 3600 ≤ d then 1
  else if 900 ≤ d then 2
  else if 225 ≤ d then 3
  else if 57 ≤ d then 4
  else if 15 ≤ d then 5
  else if 4 ≤ d then 6
  else 7

lemma mod25_div_rem {d p : ℕ} (h : (d * p ^ 2) % 25 = 2) : d % 5 = 2 ∨ d % 5 = 3 := by
  have h1 : (d * p ^ 2) % 5 = 2 := by omega
  have h5 : ((d % 5) * (p % 5) ^ 2) % 5 = 2 := by
    have hz : ((d % 5) * (p % 5) ^ 2) % 5 = (d * p ^ 2) % 5 := by
      rw [Nat.mul_mod d, Nat.pow_mod p]; simp [Nat.mul_mod]
    exact hz.trans h1
  have hfin : ∀ a x : Fin 5, (a.val * x.val ^ 2) % 5 = 2 → a.val = 2 ∨ a.val = 3 := by decide
  exact hfin ⟨d % 5, Nat.mod_lt _ (by decide)⟩ ⟨p % 5, Nat.mod_lt _ (by decide)⟩ h5

lemma root_tag_mod25 {d p q : ℕ} (hp : (d * p ^ 2) % 25 = 2) (hq : (d * q ^ 2) % 25 = 2)
    (htag : (p % 25 ≤ 12) = (q % 25 ≤ 12)) : p ≡ q [MOD 25] := by
  have hfin : ∀ a x y : Fin 25, (a.val * x.val ^ 2) % 25 = 2 → (a.val * y.val ^ 2) % 25 = 2 →
      (x.val ≤ 12) = (y.val ≤ 12) → x = y := by decide +kernel
  have hr (z : ℕ) : ((d % 25) * (z % 25) ^ 2) % 25 = (d * z ^ 2) % 25 := by
    rw [Nat.mul_mod d, Nat.pow_mod z]; simp [Nat.mul_mod]
  have hEq := hfin ⟨d % 25, Nat.mod_lt _ (by decide)⟩ ⟨p % 25, Nat.mod_lt _ (by decide)⟩
    ⟨q % 25, Nat.mod_lt _ (by decide)⟩ ((hr p).trans hp) ((hr q).trans hq) htag
  exact congrArg Fin.val hEq

lemma fibre_spacing_mod25 {b N K d x y p q : ℕ} (bp : 0 < b) (hK : K ≤ 48) (hd : 2 ≤ d)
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

lemma fibre_card_le_general {N K b d step w : ℕ} (hN : 0 < N) (hb : 0 < b) (hd : 0 < d)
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

lemma div_sqfree_and_bound {N K b a p : ℕ} (hN : K * K ≤ N) (ha : a ≤ N) (hb : b ≤ N)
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

lemma div_mod4_eq_one_of_four_dvd {b a d p : ℕ} (h4 : 4 ∣ b) (hp : p.Prime) (hp2 : 2 < p)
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

lemma diag_prime_mod4_ge13 {a p : ℕ} (hstar : a % 25 ≠ 7 ∧ a % 25 ≠ 18)
    (hp : p.Prime) (hdvd : p * p ∣ a * a + 1) : p % 4 = 1 ∧ 13 ≤ p := by
  have hp1 : p ∣ a * a + 1 := dvd_trans (dvd_mul_left p p) hdvd
  have hne2 : p ≠ 2 := by
    intro h2; subst h2
    have hmod : (a * a + 1) % 4 = 0 := Nat.mod_eq_zero_of_dvd hdvd
    have : (a % 4) * (a % 4) % 4 = (a * a) % 4 := (Nat.mul_mod a a 4).symm
    have ha4 : a % 4 < 4 := Nat.mod_lt a (by decide)
    interval_cases (a % 4) <;> omega
  have hne5 : p ≠ 5 := by
    intro h5; subst h5
    have h25 : (a * a + 1) % 25 = 0 := Nat.mod_eq_zero_of_dvd hdvd
    have hchk : ∀ x : Fin 25, (x.val * x.val + 1) % 25 = 0 → x.val = 7 ∨ x.val = 18 := by decide
    have hmod : ((a % 25) * (a % 25) + 1) % 25 = 0 := by
      have : (a * a) % 25 = ((a % 25) * (a % 25)) % 25 := Nat.mul_mod a a 25
      omega
    rcases hchk ⟨a % 25, Nat.mod_lt _ (by decide)⟩ hmod with h7 | h18
    · exact hstar.1 h7
    · exact hstar.2 h18
  have hmod4 : p % 4 = 1 := by
    have : Fact p.Prime := ⟨hp⟩
    have hsq : IsSquare (-1 : ZMod p) := by
      refine ⟨(a : ZMod p), ?_⟩
      have h0 : ((a * a + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hp1
      push_cast at h0
      linear_combination -h0
    have hne3 : p % 4 ≠ 3 := (ZMod.exists_sq_eq_neg_one_iff (p := p)).mp hsq
    have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hne2)
    omega
  have hge13 : 13 ≤ p := by
    by_contra hlt
    push Not at hlt
    have : p ≤ 12 := by omega
    interval_cases p <;> first | omega | exact absurd hp (by decide)
  exact ⟨hmod4, hge13⟩

lemma diag_band_of_eq {N a d p : ℕ} (hN : 14400 ≤ N) (ha : a ≤ N) (hd2 : 2 ≤ d)
    (heq : d * (p * p) = a * a + 1) (hbig : N < 120 * p) :
    ∃ k < diagBands120 d, 2 ^ k * N < 120 * p ∧ 120 * p ≤ 2 ^ (k + 1) * N := by
  have hupper : d * (120 * p) ^ 2 ≤ 14400 * (N * N + 1) := by
    have h1 : a * a + 1 ≤ N * N + 1 := by nlinarith
    have h2 : d * (120 * p) ^ 2 = 14400 * (d * (p * p)) := by ring
    rw [h2, heq]; exact Nat.mul_le_mul_left 14400 h1
  have htop : 120 * p ≤ 2 ^ (diagBands120 d) * N := by
    unfold diagBands120
    split_ifs with h1 h2 h3 h4 h5 h6
    · have : (120 * p) ^ 2 < (2 * N + 1) ^ 2 := by nlinarith
      nlinarith
    · have : (120 * p) ^ 2 < (4 * N + 1) ^ 2 := by nlinarith
      nlinarith
    · have : (120 * p) ^ 2 < (8 * N + 1) ^ 2 := by nlinarith
      nlinarith
    · have : (120 * p) ^ 2 < (16 * N + 1) ^ 2 := by nlinarith
      nlinarith
    · have : (120 * p) ^ 2 < (32 * N + 1) ^ 2 := by nlinarith
      nlinarith
    · have : (120 * p) ^ 2 < (64 * N + 1) ^ 2 := by nlinarith
      nlinarith
    · have : (120 * p) ^ 2 < (128 * N + 1) ^ 2 := by nlinarith
      nlinarith
  have hex : ∀ m : ℕ, 120 * p ≤ 2 ^ m * N → ∃ k < m, 2 ^ k * N < 120 * p ∧ 120 * p ≤ 2 ^ (k + 1) * N := by
    intro m
    induction m with
    | zero => intro h0; simp at h0; omega
    | succ m ih =>
      intro hm
      by_cases hlt : 2 ^ m * N < 120 * p
      · exact ⟨m, Nat.lt_succ_self m, hlt, hm⟩
      · obtain ⟨k, hkm, h1, h2⟩ := ih (by omega)
        exact ⟨k, Nat.lt_succ_of_lt hkm, h1, h2⟩
  exact hex (diagBands120 d) htop

lemma primesLE_mod4_gt_32768_wheel60 (X : ℕ) (hX : 32768 ≤ X) :
    ((Nat.primesLE X).filter (fun p => 32768 < p ∧ p % 4 = 1)).card ≤
      8 * ((X - 32768) / 60 + 1) := by
  let S := (Nat.primesLE X).filter (fun p => 32768 < p ∧ p % 4 = 1)
  let goodR : Finset ℕ := ({1, 13, 17, 29, 37, 41, 49, 53} : Finset ℕ)
  have hgood_card : goodR.card = 8 := by decide
  have hsub : S ⊆ goodR.biUnion (fun r => (Finset.Icc 32769 X).filter (fun p => p % 60 = r)) := by
    intro p hp
    have ⟨hm, hgt, h4⟩ := Finset.mem_filter.mp hp
    have ⟨hle, hpr⟩ := Nat.mem_primesLE.mp hm
    have h3 : p % 3 ≠ 0 := fun h => by
      rcases hpr.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h) with h1 | h2 <;> omega
    have h5 : p % 5 ≠ 0 := fun h => by
      rcases hpr.eq_one_or_self_of_dvd 5 (Nat.dvd_of_mod_eq_zero h) with h1 | h2 <;> omega
    have hmem : p % 60 ∈ goodR := by
      have hlt60 : p % 60 < 60 := Nat.mod_lt p (by decide)
      have h4' : (p % 60) % 4 = 1 := by omega
      have h3' : (p % 60) % 3 ≠ 0 := by omega
      have h5' : (p % 60) % 5 ≠ 0 := by omega
      have hchk : ∀ x : Fin 60, x.val % 4 = 1 → x.val % 3 ≠ 0 → x.val % 5 ≠ 0 → x.val ∈ goodR := by decide
      exact hchk ⟨p % 60, hlt60⟩ h4' h3' h5'
    exact Finset.mem_biUnion.mpr ⟨p % 60, hmem, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hle⟩, rfl⟩⟩
  have hcls : ∀ r ∈ goodR, ((Finset.Icc 32769 X).filter (fun p => p % 60 = r)).card ≤ (X - 32768) / 60 + 1 := by
    intro r _
    have hinj : Set.InjOn (fun p => (p - 32769) / 60)
        (((Finset.Icc 32769 X).filter (fun p => p % 60 = r)) : Set ℕ) := by
      intro x hx y hy hdiv
      dsimp only at hdiv
      have hxI := Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1
      have hyI := Finset.mem_Icc.mp (Finset.mem_filter.mp hy).1
      have hxr := (Finset.mem_filter.mp hx).2
      have hyr := (Finset.mem_filter.mp hy).2
      omega
    have hmaps : Set.MapsTo (fun p => (p - 32769) / 60)
        (((Finset.Icc 32769 X).filter (fun p => p % 60 = r)) : Set ℕ)
        ((Finset.range ((X - 32768) / 60 + 1)) : Set ℕ) := by
      intro x hx
      have hxI := Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)))
    simpa using Finset.card_le_card_of_injOn (fun p => (p - 32769) / 60) hmaps hinj
  calc S.card
      ≤ (goodR.biUnion (fun r => (Finset.Icc 32769 X).filter (fun p => p % 60 = r))).card := Finset.card_le_card hsub
    _ ≤ ∑ r ∈ goodR, ((Finset.Icc 32769 X).filter (fun p => p % 60 = r)).card := Finset.card_biUnion_le
    _ ≤ ∑ _r ∈ goodR, ((X - 32768) / 60 + 1) := Finset.sum_le_sum hcls
    _ = 8 * ((X - 32768) / 60 + 1) := by simp [hgood_card]

lemma diag_two_roots_mod_psq {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ∃ r₁ r₂ : ℕ, ∀ a : ℕ, p * p ∣ a * a + 1 → a % (p * p) = r₁ ∨ a % (p * p) = r₂ := by
  by_cases hex : ∃ a₀ : ℕ, p * p ∣ a₀ * a₀ + 1
  · obtain ⟨a₀, ha₀⟩ := hex
    have hpp : 0 < p * p := Nat.mul_pos hp.pos hp.pos
    refine ⟨a₀ % (p * p), (p * p - a₀ % (p * p)) % (p * p), fun a ha => ?_⟩
    have hdivZ : ((p * p : ℕ) : ℤ) ∣ ((a : ℤ) + (a₀ : ℤ)) * ((a : ℤ) - (a₀ : ℤ)) := by
      have h1 : ((p * p : ℕ) : ℤ) ∣ ((a : ℤ) ^ 2 + 1) := by
        simpa [pow_two] using Int.natCast_dvd_natCast.mpr ha
      have h2 : ((p * p : ℕ) : ℤ) ∣ ((a₀ : ℤ) ^ 2 + 1) := by
        simpa [pow_two] using Int.natCast_dvd_natCast.mpr ha₀
      have hsub := dvd_sub h1 h2
      rwa [show ((a : ℤ) ^ 2 + 1) - ((a₀ : ℤ) ^ 2 + 1) = ((a : ℤ) + (a₀ : ℤ)) * ((a : ℤ) - (a₀ : ℤ)) by ring] at hsub
    have hnotboth : ¬ ((p : ℤ) ∣ (a : ℤ) + (a₀ : ℤ) ∧ (p : ℤ) ∣ (a : ℤ) - (a₀ : ℤ)) := by
      rintro ⟨h1, h2⟩
      have h2a0 : (p : ℤ) ∣ 2 * (a₀ : ℤ) := by
        have := dvd_sub h1 h2
        rwa [show ((a : ℤ) + (a₀ : ℤ)) - ((a : ℤ) - (a₀ : ℤ)) = 2 * (a₀ : ℤ) by ring] at this
      have h2a0N : p ∣ 2 * a₀ := Int.natCast_dvd_natCast.mp (by simpa using h2a0)
      have hpa0 : p ∣ a₀ := (hp.dvd_mul.mp h2a0N).resolve_left (fun h => by
        rcases Nat.prime_two.eq_one_or_self_of_dvd p h with h1' | h2'
        · exact hp.ne_one h1'
        · exact hp2 h2')
      have hp1 : p ∣ 1 := (Nat.dvd_add_right (dvd_mul_of_dvd_left hpa0 a₀)).mp (dvd_trans (dvd_mul_left p p) ha₀)
      exact hp.one_lt.ne' (Nat.dvd_one.mp hp1)
    have hor : ((p * p : ℕ) : ℤ) ∣ (a : ℤ) + (a₀ : ℤ) ∨ ((p * p : ℕ) : ℤ) ∣ (a : ℤ) - (a₀ : ℤ) := by
      by_cases hadd : (p : ℤ) ∣ (a : ℤ) + (a₀ : ℤ)
      · left
        have hnsub : ¬ (p : ℤ) ∣ (a : ℤ) - (a₀ : ℤ) := fun hs => hnotboth ⟨hadd, hs⟩
        have hcop : IsCoprime ((p * p : ℕ) : ℤ) ((a : ℤ) - (a₀ : ℤ)) := by
          have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
          have h1 : IsCoprime (p : ℤ) ((a : ℤ) - (a₀ : ℤ)) := (hpZ.coprime_iff_not_dvd).mpr hnsub
          simpa [Nat.cast_mul] using h1.mul_left h1
        exact hcop.dvd_of_dvd_mul_right hdivZ
      · right
        have hcop : IsCoprime ((p * p : ℕ) : ℤ) ((a : ℤ) + (a₀ : ℤ)) := by
          have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
          have h1 : IsCoprime (p : ℤ) ((a : ℤ) + (a₀ : ℤ)) := (hpZ.coprime_iff_not_dvd).mpr hadd
          simpa [Nat.cast_mul] using h1.mul_left h1
        exact hcop.dvd_of_dvd_mul_left hdivZ
    rcases hor with haddZ | hsubZ
    · right
      have haddN : p * p ∣ a + a₀ := Int.natCast_dvd_natCast.mp (by simpa using haddZ)
      have hm : (a + a₀) % (p * p) = 0 := Nat.mod_eq_zero_of_dvd haddN
      have h1 : (a % (p * p) + a₀ % (p * p)) % (p * p) = 0 := by rwa [← Nat.add_mod]
      have ha_lt : a % (p * p) < p * p := Nat.mod_lt a hpp
      have ha0_lt : a₀ % (p * p) < p * p := Nat.mod_lt a₀ hpp
      by_cases h0 : a₀ % (p * p) = 0
      · rw [h0] at h1 ⊢; simp only [add_zero, Nat.sub_zero, Nat.mod_self] at h1 ⊢
        rw [Nat.mod_eq_of_lt ha_lt] at h1; exact h1
      · have hsum : a % (p * p) + a₀ % (p * p) = p * p := by
          have hgt : 0 < a % (p * p) + a₀ % (p * p) := by omega
          have hlt2 : a % (p * p) + a₀ % (p * p) < 2 * (p * p) := by omega
          obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero h1
          have hk1 : k = 1 := by nlinarith
          rw [hk1, mul_one] at hk; exact hk
        have hdiff : a % (p * p) = p * p - a₀ % (p * p) := by omega
        rw [hdiff]
        exact (Nat.mod_eq_of_lt (by omega)).symm
    · left
      have hmod : (a₀ : ℤ) ≡ (a : ℤ) [ZMOD (p * p : ℕ)] := Int.modEq_iff_dvd.mpr hsubZ
      exact (Int.natCast_modEq_iff.mp hmod).symm
  · exact ⟨0, 0, fun a ha => (hex ⟨a, ha⟩).elim⟩

lemma diag_weight_120_le :
    ((List.range 14400).filter isDiagAdmissible120 |>.map diagBands120).sum ≤ 3744 := by
  decide +kernel

lemma card_Icc_mod_ge {N m r : ℕ} (hm : 0 < m) (hr : r < m) :
    N / m ≤ ((Finset.Icc 1 N).filter (fun a => a % m = r)).card + 1 := by
  let f (k : ℕ) : ℕ := k * m + r
  have hinj : Set.InjOn f ((Finset.Ico 1 (N / m)) : Set ℕ) := by
    intro x _ y _ h; dsimp [f] at h; nlinarith
  have hmaps : Set.MapsTo f ((Finset.Ico 1 (N / m)) : Set ℕ)
      (((Finset.Icc 1 N).filter (fun a => a % m = r)) : Set ℕ) := by
    intro k hk
    have ⟨hk1, hkl⟩ := Finset.mem_Ico.mp hk
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by dsimp [f]; nlinarith, ?_⟩, ?_⟩
    · dsimp [f]
      have h1 : (k + 1) * m ≤ (N / m) * m := Nat.mul_le_mul_right m hkl
      have h2 : (N / m) * m ≤ N := Nat.div_mul_le_self N m
      nlinarith
    · dsimp [f]; rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr]
  have hc := Finset.card_le_card_of_injOn f hmaps hinj
  simp only [Nat.card_Ico] at hc
  omega

lemma card_Icc_mod_coprime_ge {N m₁ m₂ r₁ r₂ : ℕ} (hcop : Nat.Coprime m₁ m₂)
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hr₁ : r₁ < m₁) (hr₂ : r₂ < m₂) :
    N / (m₁ * m₂) ≤ ((Finset.Icc 1 N).filter (fun a => a % m₁ = r₁ ∧ a % m₂ = r₂)).card + 1 := by
  let x := Nat.chineseRemainder hcop r₁ r₂
  let r := x.val % (m₁ * m₂)
  have hm : 0 < m₁ * m₂ := Nat.mul_pos hm₁ hm₂
  have hr : r < m₁ * m₂ := Nat.mod_lt _ hm
  have hsub : (Finset.Icc 1 N).filter (fun a => a % (m₁ * m₂) = r) ⊆
      (Finset.Icc 1 N).filter (fun a => a % m₁ = r₁ ∧ a % m₂ = r₂) := by
    intro a ha
    have ⟨haI, har⟩ := Finset.mem_filter.mp ha
    have hmod : a ≡ x.val [MOD m₁ * m₂] := by change a % (m₁ * m₂) = x.val % (m₁ * m₂); exact har
    have ⟨h1, h2⟩ := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mpr hmod
    have h1' : a % m₁ = r₁ := by
      have := h1.trans x.property.1; change a % m₁ = r₁ % m₁ at this; rwa [Nat.mod_eq_of_lt hr₁] at this
    have h2' : a % m₂ = r₂ := by
      have := h2.trans x.property.2; change a % m₂ = r₂ % m₂ at this; rwa [Nat.mod_eq_of_lt hr₂] at this
    exact Finset.mem_filter.mpr ⟨haI, h1', h2'⟩
  have h1 := card_Icc_mod_ge (N := N) hm hr
  have h2 := Finset.card_le_card hsub
  omega

lemma nat_div_le_real_0 (a b : ℕ) (hb : 0 < b) : ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / (b : ℝ) := by
  rw [le_div_iff₀ (by exact_mod_cast hb)]
  exact_mod_cast Nat.div_mul_le_self a b

lemma nat_div_ge_real_0 (a b : ℕ) (hb : 0 < b) : (a : ℝ) / (b : ℝ) - 1 ≤ ((a / b : ℕ) : ℝ) := by
  have h1 : a < (a / b) * b + b := Nat.lt_div_mul_add hb
  have h2 : (a : ℝ) < ((a / b : ℕ) : ℝ) * (b : ℝ) + (b : ℝ) := by exact_mod_cast h1
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [sub_le_iff_le_add, div_le_iff₀ hbR]; nlinarith

lemma card_IsStar_psq_le_impl {N p c : ℕ} (hp : p.Prime) (hp13 : 13 ≤ p) (hc : c < p * p) :
    (((Finset.Icc 1 N).filter (fun a => (a % 25 ≠ 7 ∧ a % 25 ≠ 18) ∧ a % (p * p) = c)).card : ℝ) ≤
      (23 / 25 : ℝ) * (N : ℝ) / (p : ℝ) ^ 2 + 5 := by
  let A := (Finset.Icc 1 N).filter (fun a => a % (p * p) = c)
  let B7 := A.filter (fun a => a % 25 = 7)
  let B18 := A.filter (fun a => a % 25 = 18)
  let S := (Finset.Icc 1 N).filter (fun a => (a % 25 ≠ 7 ∧ a % 25 ≠ 18) ∧ a % (p * p) = c)
  have hdisj1 : Disjoint B7 B18 := Finset.disjoint_left.mpr fun a h1 h2 => by
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hdisj2 : Disjoint S (B7 ∪ B18) := Finset.disjoint_left.mpr fun a h1 h2 => by
    have hst := (Finset.mem_filter.mp h1).2.1
    rcases Finset.mem_union.mp h2 with h7 | h18
    · exact hst.1 (Finset.mem_filter.mp h7).2
    · exact hst.2 (Finset.mem_filter.mp h18).2
  have hsub : S ∪ (B7 ∪ B18) ⊆ A := fun a ha => by
    rcases Finset.mem_union.mp ha with hs | hu
    · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hs).1, (Finset.mem_filter.mp hs).2.2⟩
    · rcases Finset.mem_union.mp hu with h7 | h18
      · exact (Finset.mem_filter.mp h7).1
      · exact (Finset.mem_filter.mp h18).1
  have hcard : S.card + B7.card + B18.card ≤ A.card := by
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1] at h1; omega
  have hA : A.card ≤ N / (p * p) + 1 := card_Icc_mod_le N (p * p) c (Nat.mul_pos hp.pos hp.pos)
  have hcop : Nat.Coprime 25 (p * p) := by
    rw [show (25 : ℕ) = 5 ^ 2 by decide, ← pow_two]
    exact ((Nat.prime_five.coprime_iff_not_dvd.mpr (fun h => by
      rcases hp.eq_one_or_self_of_dvd 5 h with h1 | h5 <;> omega)).pow_left 2).pow_right 2
  have hB7_eq : B7 = (Finset.Icc 1 N).filter (fun a => a % 25 = 7 ∧ a % (p * p) = c) := by
    ext a; simp only [B7, A, Finset.mem_filter]; tauto
  have hB18_eq : B18 = (Finset.Icc 1 N).filter (fun a => a % 25 = 18 ∧ a % (p * p) = c) := by
    ext a; simp only [B18, A, Finset.mem_filter]; tauto
  have hpp : 0 < p * p := Nat.mul_pos hp.pos hp.pos
  have hB7 := hB7_eq ▸ card_Icc_mod_coprime_ge (N := N) hcop (by decide) hpp (by decide : 7 < 25) hc
  have hB18 := hB18_eq ▸ card_Icc_mod_coprime_ge (N := N) hcop (by decide) hpp (by decide : 18 < 25) hc
  have hcardR : (S.card : ℝ) + (B7.card : ℝ) + (B18.card : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hcard
  have hAR : (A.card : ℝ) ≤ ((N / (p * p) : ℕ) : ℝ) + 1 := by exact_mod_cast hA
  have hB7R : ((N / (25 * (p * p)) : ℕ) : ℝ) ≤ (B7.card : ℝ) + 1 := by exact_mod_cast hB7
  have hB18R : ((N / (25 * (p * p)) : ℕ) : ℝ) ≤ (B18.card : ℝ) + 1 := by exact_mod_cast hB18
  have hdivA := nat_div_le_real_0 N (p * p) hpp
  have hdivB := nat_div_ge_real_0 N (25 * (p * p)) (Nat.mul_pos (by decide) hpp)
  have heqA : (N : ℝ) / ((p * p : ℕ) : ℝ) = (N : ℝ) / (p : ℝ) ^ 2 := by push_cast; ring
  have heqB : (N : ℝ) / ((25 * (p * p) : ℕ) : ℝ) = (1 / 25 : ℝ) * (N : ℝ) / (p : ℝ) ^ 2 := by push_cast; ring
  linarith [show (23 / 25 : ℝ) * (N : ℝ) / (p : ℝ) ^ 2 = (N : ℝ) / (p : ℝ) ^ 2 - 2 * ((1 / 25 : ℝ) * (N : ℝ) / (p : ℝ) ^ 2) by ring]

lemma card_IsStar_mod4_psq_le_impl {N p r c : ℕ} (hp : p.Prime) (hp13 : 13 ≤ p) (hr : r < 4) (hc : c < p * p) :
    (((Finset.Icc 1 N).filter (fun a => (a % 25 ≠ 7 ∧ a % 25 ≠ 18) ∧ a % 4 = r ∧ a % (p * p) = c)).card : ℝ) ≤
      (23 / 100 : ℝ) * (N : ℝ) / (p : ℝ) ^ 2 + 5 := by
  let A := (Finset.Icc 1 N).filter (fun a => a % 4 = r ∧ a % (p * p) = c)
  let B7 := A.filter (fun a => a % 25 = 7)
  let B18 := A.filter (fun a => a % 25 = 18)
  let S := (Finset.Icc 1 N).filter (fun a => (a % 25 ≠ 7 ∧ a % 25 ≠ 18) ∧ a % 4 = r ∧ a % (p * p) = c)
  have hdisj1 : Disjoint B7 B18 := Finset.disjoint_left.mpr fun a h1 h2 => by
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hdisj2 : Disjoint S (B7 ∪ B18) := Finset.disjoint_left.mpr fun a h1 h2 => by
    have hst := (Finset.mem_filter.mp h1).2.1
    rcases Finset.mem_union.mp h2 with h7 | h18
    · exact hst.1 (Finset.mem_filter.mp h7).2
    · exact hst.2 (Finset.mem_filter.mp h18).2
  have hsub : S ∪ (B7 ∪ B18) ⊆ A := fun a ha => by
    rcases Finset.mem_union.mp ha with hs | hu
    · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hs).1, (Finset.mem_filter.mp hs).2.2⟩
    · rcases Finset.mem_union.mp hu with h7 | h18
      · exact (Finset.mem_filter.mp h7).1
      · exact (Finset.mem_filter.mp h18).1
  have hcard : S.card + B7.card + B18.card ≤ A.card := by
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1] at h1; omega
  have hcop4 : Nat.Coprime 4 (p * p) := by
    rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_two]
    exact ((Nat.prime_two.coprime_iff_not_dvd.mpr (fun h => by
      rcases hp.eq_one_or_self_of_dvd 2 h with h1 | h2 <;> omega)).pow_left 2).pow_right 2
  have hcop25 : Nat.Coprime 25 (p * p) := by
    rw [show (25 : ℕ) = 5 ^ 2 by decide, ← pow_two]
    exact ((Nat.prime_five.coprime_iff_not_dvd.mpr (fun h => by
      rcases hp.eq_one_or_self_of_dvd 5 h with h1 | h5 <;> omega)).pow_left 2).pow_right 2
  have hcop100 : Nat.Coprime 100 (p * p) := (show (100 : ℕ) = 25 * 4 by decide) ▸ hcop25.mul_left hcop4
  have hA : A.card ≤ N / (4 * (p * p)) + 1 := card_Icc_mod_coprime_le (by decide) (Nat.mul_pos hp.pos hp.pos) hcop4
  let r7 := (Nat.chineseRemainder (by decide : Nat.Coprime 25 4) 7 r).val % 100
  let r18 := (Nat.chineseRemainder (by decide : Nat.Coprime 25 4) 18 r).val % 100
  have hB_ge : ∀ r25 < 25,
      N / (100 * (p * p)) ≤ (A.filter (fun a => a % 25 = r25)).card + 1 := by
    intro r25 hr25
    let x := Nat.chineseRemainder (by decide : Nat.Coprime 25 4) r25 r
    have hsubB : (Finset.Icc 1 N).filter (fun a => a % 100 = x.val % 100 ∧ a % (p * p) = c) ⊆
        A.filter (fun a => a % 25 = r25) := fun a ha => by
      have ⟨haI, h100, hpc⟩ := Finset.mem_filter.mp ha
      have hmod : a ≡ x.val [MOD 25 * 4] := h100
      have ⟨h25, h4⟩ := (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 25 4)).mpr hmod
      have ha25 : a % 25 = r25 := by
        have := h25.trans x.property.1; change a % 25 = r25 % 25 at this; rwa [Nat.mod_eq_of_lt hr25] at this
      have ha4 : a % 4 = r := by
        have := h4.trans x.property.2; change a % 4 = r % 4 at this; rwa [Nat.mod_eq_of_lt hr] at this
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨haI, ha4, hpc⟩, ha25⟩
    have hpp : 0 < p * p := Nat.mul_pos hp.pos hp.pos
    have h1 := card_Icc_mod_coprime_ge (N := N) hcop100 (by decide) hpp (Nat.mod_lt x.val (by decide)) hc
    have h2 := Finset.card_le_card hsubB
    omega
  have hpp : 0 < p * p := Nat.mul_pos hp.pos hp.pos
  have hB7 := hB_ge 7 (by decide)
  have hB18 := hB_ge 18 (by decide)
  have hcardR : (S.card : ℝ) + (B7.card : ℝ) + (B18.card : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hcard
  have hAR : (A.card : ℝ) ≤ ((N / (4 * (p * p)) : ℕ) : ℝ) + 1 := by exact_mod_cast hA
  have hB7R : ((N / (100 * (p * p)) : ℕ) : ℝ) ≤ (B7.card : ℝ) + 1 := by exact_mod_cast hB7
  have hB18R : ((N / (100 * (p * p)) : ℕ) : ℝ) ≤ (B18.card : ℝ) + 1 := by exact_mod_cast hB18
  have hdivA := nat_div_le_real_0 N (4 * (p * p)) (Nat.mul_pos (by decide) hpp)
  have hdivB := nat_div_ge_real_0 N (100 * (p * p)) (Nat.mul_pos (by decide) hpp)
  have heqA : (N : ℝ) / ((4 * (p * p) : ℕ) : ℝ) = (1 / 4 : ℝ) * (N : ℝ) / (p : ℝ) ^ 2 := by push_cast; ring
  have heqB : (N : ℝ) / ((100 * (p * p) : ℕ) : ℝ) = (1 / 100 : ℝ) * (N : ℝ) / (p : ℝ) ^ 2 := by push_cast; ring
  linarith [show (23 / 100 : ℝ) * (N : ℝ) / (p : ℝ) ^ 2 = (1 / 4 : ℝ) * (N : ℝ) / (p : ℝ) ^ 2 - 2 * ((1 / 100 : ℝ) * (N : ℝ) / (p : ℝ) ^ 2) by ring]

lemma prime_chain_53 :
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

lemma prime_chain_37 :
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

lemma prime_chain_29 :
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

end OMA.P_Erdos848_R1_H2_R1_H1
end Middle848

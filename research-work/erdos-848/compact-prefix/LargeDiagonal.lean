import FareySquare

namespace Erdos848Farey

def exceptional : List ℕ :=
  [275807,959409,1166876,1372210,1607521,1620050,1764132,2205718,2603491,
   3217707,3434907,3881493,3940598,4015932,4697282,4832118,4900493]

private def accepted (x q : ℕ) : Bool :=
  decide (q ≤ 100000) || decide (5000000 < x) || exceptional.contains x

abbrev Bracket := ℕ × ℕ × ℕ × ℕ

def checkK (seed : ℕ → Bracket) (k : ℕ) : Bool :=
  let a := k.sqrt
  if a*a=k ∨ k%4=0 ∨ k%4=3 then true else
    let cap := 5000000 / a
    let (u,b,w,d) := seed k
    decide (0<b ∧ 0<d ∧ b≤100000 ∧ w*b=u*d+1 ∧ u*u<k*b*b ∧ k*d*d≤w*w)
      && checkPath accepted k cap 26 u b w d

private theorem residues : ∀ i j l : Fin 4,
    (i.val*j.val*j.val)%4 = (l.val*l.val+1)%4 → i.val=1 ∨ i.val=2 := by decide

/-- Every large square divisor of a diagonal product in the five-million
prefix occurs at one of these seventeen inputs. The divisor need not be prime. -/
theorem large_square_exception_of_checks (seed : ℕ → Bracket)
    (checked : ∀ k < 2500, checkK seed k = true)
    {x q : ℕ} (hx : 1 ≤ x) (hcap : x ≤ 5000000)
    (hbig : 100000 < q) (hdiv : q*q ∣ x*x+1) : x ∈ exceptional := by
  obtain ⟨k,hk⟩ := hdiv
  have hp : k*q*q=x*x+1 := by nlinarith only [hk]
  have hkpos : 0 < k := by
    by_contra! h
    have : k=0 := by omega
    simp [this] at hk
  have hqq : 100001*100001 ≤ q*q := Nat.mul_self_le_mul_self (by omega : 100001 ≤ q)
  have hxx := Nat.mul_self_le_mul_self hcap
  have hK : k < 2500 := by
    by_contra! h
    have hm := Nat.mul_le_mul h hqq
    nlinarith only [hp,hxx,hm]
  let a := Nat.sqrt k
  have hlo : a*a ≤ k := Nat.sqrt_le k
  have hhi : k < (a+1)*(a+1) := Nat.lt_succ_sqrt k
  have h2 : 1 < q*q := by omega
  have hlt : a*q < x := by
    by_contra! h
    have hh := Nat.mul_self_le_mul_self h
    by_cases hs : a*a=k
    · have h' : x<a*q := by
        by_contra! hn
        have hn' := Nat.mul_self_le_mul_self hn
        have hs' := congrArg (fun z : ℕ => z*(q*q)) hs
        nlinarith only [hp,hn',hs']
      have h'':= Nat.mul_self_le_mul_self (Nat.succ_le_of_lt h')
      have hs' := congrArg (fun z : ℕ => z*(q*q)) hs
      nlinarith only [hp,h'',hs',hx]
    · have hh' := Nat.mul_le_mul_right (q*q) (show a*a+1 ≤ k by omega)
      nlinarith only [hp,hh,hh',h2]
  have ha : 0 < a := by
    by_contra! h
    have he : a=0 := by omega
    simp [he] at hhi
    omega
  have hnonsq : a*a ≠ k := by
    intro hs
    have h' := Nat.mul_self_lt_mul_self hlt
    have hs' := congrArg (fun z : ℕ => z*(q*q)) hs
    nlinarith only [h',hs',hp]
  have hres := residues ⟨k%4, Nat.mod_lt _ (by decide)⟩
    ⟨q%4,Nat.mod_lt _ (by decide)⟩ ⟨x%4,Nat.mod_lt _ (by decide)⟩
    (by simpa only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod] using congrArg (fun n : ℕ => n%4) hp)
  change k%4=1 ∨ k%4=2 at hres
  have hn : ¬ (a*a=k ∨ k%4=0 ∨ k%4=3) := by omega
  have hcheck := checked k hK
  rcases hseed : seed k with ⟨u,b,w,d⟩
  simp only [checkK, ← show a = k.sqrt from rfl, hn, ite_false, hseed,
    Bool.and_eq_true, decide_eq_true_eq] at hcheck
  obtain ⟨⟨hb,hd,hbsmall,hdet,hbelow,habove⟩,hpath⟩ := hcheck
  have hQ : q ≤ 5000000/a := (Nat.le_div_iff_mul_le ha).2 (by simpa [Nat.mul_comm] using (Nat.le_trans (Nat.le_of_lt hlt) hcap))
  have hqx : q ≤ x := by
    have hh := Nat.mul_le_mul_right q ha
    omega
  have ⟨hleft,hright⟩ := bracket_contains hb hd (by omega) hqx hbelow habove hp
  have hresult := checkPath_sound accepted k (5000000/a) 26 u b w d x q
    hpath hb hd hdet hleft hright (by omega) hQ hqx hp
  simpa [accepted, Nat.not_le.mpr hbig, Nat.not_lt.mpr hcap] using hresult

end Erdos848Farey

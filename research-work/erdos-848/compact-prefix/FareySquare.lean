import Mathlib.Tactic.Linarith
import Mathlib.Data.Nat.Sqrt

namespace Erdos848Farey

private theorem denominator_bound {a b c d x q : ℕ}
    (hdet : c*b = a*d+1) (hl : a*q < x*b) (hu : x*d < c*q) : b+d ≤ q := by
  have h₁ := Nat.mul_le_mul_left d (Nat.succ_le_of_lt hl)
  have h₂ := Nat.mul_le_mul_left b (Nat.succ_le_of_lt hu)
  have h₃ := congrArg (fun z : ℕ => z*q) hdet
  nlinarith only [h₁,h₂,h₃]

private theorem right_of_lower {k u s x q : ℕ} (hqs : s ≤ q) (hqx : q ≤ x)
    (hks : u*u < k*s*s) (hp : k*q*q=x*x+1) (hq : 0 < q) :
    u*q ≤ x*s := by
  by_contra! hn
  have h₁ := Nat.mul_self_le_mul_self (Nat.succ_le_of_lt hn)
  have h₂ := Nat.mul_lt_mul_of_pos_right hks (Nat.mul_pos hq hq)
  have h₃ := congrArg (fun z : ℕ => z*(s*s)) hp
  have h₄ := Nat.mul_le_mul_right s (hqs.trans hqx)
  nlinarith only [h₁,h₂,h₃,h₄]

private theorem left_of_upper {k u s x q : ℕ} (hs : 0 < s)
    (hks : k*s*s ≤ u*u) (hp : k*q*q=x*x+1) : x*s < u*q := by
  by_contra! hn
  have h₁ := Nat.mul_self_le_mul_self hn
  have h₂ := Nat.mul_le_mul_right (q*q) hks
  have h₃ := congrArg (fun z : ℕ => z*(s*s)) hp
  have h₄ := Nat.mul_pos hs hs
  nlinarith only [h₁,h₂,h₃,h₄]

private theorem hit_is_exact {k u s x q : ℕ} (hs : 0 < s) (hqs : s ≤ q)
    (hks : u*u < k*s*s) (hp : k*q*q=x*x+1) (heq : u*q=x*s) :
    q=s ∧ x=u := by
  have h₁ := congrArg (fun z : ℕ => z*z) heq
  have h₂ := Nat.mul_le_mul_right (q*q) (Nat.succ_le_of_lt hks)
  have h₃ := congrArg (fun z : ℕ => z*(s*s)) hp
  have hsq : q*q ≤ s*s := by nlinarith only [h₁,h₂,h₃]
  have he : q=s := by
    apply Nat.le_antisymm _ hqs
    by_contra! hlt
    exact (Nat.not_lt_of_ge hsq) (Nat.mul_self_lt_mul_self hlt)
  subst q
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_right hs heq.symm⟩

/-- A certified short-denominator bracket already contains every larger
denominator solution. This skips the initial part of the Farey path. -/
theorem bracket_contains {k a b c d x q : ℕ} (hb : 0 < b) (hd : 0 < d)
    (hsmall : b < q) (hqx : q ≤ x) (hl : a*a < k*b*b) (hu : k*d*d ≤ c*c)
    (hp : k*q*q=x*x+1) : a*q < x*b ∧ x*d < c*q := by
  have hr := right_of_lower hsmall.le hqx hl hp (by omega)
  have hne : a*q ≠ x*b := by
    intro he
    have hsame := (hit_is_exact hb hsmall.le hl hp he).1
    omega
  exact ⟨Nat.lt_of_le_of_ne hr hne, left_of_upper hd hu hp⟩

/-- Traverse consecutive Farey bounds around the positive square root of k.
At a lower mediant whose Pell error is one, check the pair against the caller's test. -/
def checkPath (accept : ℕ → ℕ → Bool) (k Q : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | fuel+1, a, b, c, d =>
    let u := a+c
    let s := b+d
    if Q < s then true
    else if u*u < k*s*s then
      (if k*s*s = u*u+1 then accept u s else true) &&
        checkPath accept k Q fuel u s c d
    else checkPath accept k Q fuel a b u s

theorem checkPath_sound (accept : ℕ → ℕ → Bool) (k Q fuel a b c d x q : ℕ)
    (hcheck : checkPath accept k Q fuel a b c d = true)
    (hb : 0 < b) (hd : 0 < d) (hdet : c*b=a*d+1)
    (hl : a*q < x*b) (hu : x*d < c*q)
    (hq : 0 < q) (hQ : q ≤ Q) (hqx : q ≤ x) (hp : k*q*q=x*x+1) :
    accept x q = true := by
  induction fuel generalizing a b c d with
  | zero => simp [checkPath] at hcheck
  | succ fuel ih =>
    have hden := denominator_bound hdet hl hu
    have hcap : ¬ Q < b+d := by omega
    simp only [checkPath,hcap,if_false] at hcheck
    by_cases hks : (a+c)*(a+c)<k*(b+d)*(b+d)
    · simp only [hks,if_true,Bool.and_eq_true] at hcheck
      have hr := right_of_lower hden hqx hks hp hq
      by_cases hmatch : (a+c)*q=x*(b+d)
      · obtain ⟨rfl,hx⟩ := hit_is_exact (by omega) hden hks hp hmatch
        subst x
        simpa [hp] using hcheck.1
      · exact ih _ _ _ _ hcheck.2 (by omega) hd (by nlinarith only [hdet])
          (by omega) hu
    · simp only [hks,if_false] at hcheck
      exact ih _ _ _ _ hcheck hb (by omega) (by nlinarith only [hdet])
        hl (left_of_upper (by omega) (by omega) hp)

end Erdos848Farey

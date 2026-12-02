import Init.Data.Nat.Bitwise.Lemmas

namespace Erdos848Coverage

private theorem among_three {m s r : Nat} (hs : s < 3*m) (h : s%m=r) :
    s=r ∨ s=r+m ∨ s=r+2*m := by
  by_cases h1 : s<m
  · left
    simpa only [Nat.mod_eq_of_lt h1] using h
  rw [Nat.mod_eq_sub_mod (by omega : s ≥ m)] at h
  by_cases h2 : s-m<m
  · rw [Nat.mod_eq_of_lt h2] at h
    omega
  rw [Nat.mod_eq_sub_mod (by omega : s-m ≥ m),
    Nat.mod_eq_of_lt (by omega : s-m-m<m)] at h
  omega

def periodicRoot (m r : Nat) : Nat := (2^r ||| 2^(r+m)) ||| 2^(r+2*m)

theorem periodicRoot_marks {m r base i : Nat} (hm : 125 ≤ m) (hi : i<250)
    (hr : (base+i+1)%m = r) :
    ((periodicRoot m r) >>> ((base+1)%m)).testBit i = true := by
  have hs : (base+1)%m+i < 3*m := by have := Nat.mod_lt (base+1) (by omega : 0<m); omega
  have hmod : ((base+1)%m+i)%m = r := by
    rw [Nat.mod_add_mod, show base+1+i = base+i+1 by omega]
    exact hr
  have h := among_three hs hmod
  simp only [Nat.testBit_shiftRight, periodicRoot, Nat.testBit_or, Nat.testBit_two_pow,
    Bool.or_eq_true, decide_eq_true_eq]
  omega

def shiftedPeriod (m r base : Nat) : Nat :=
  (periodicRoot m r ||| periodicRoot m (m-r)) >>> ((base+1)%m)

theorem shiftedPeriod_marks {m r base i : Nat} (hm : 125 ≤ m) (hi : i<250)
    (hr : (base+i+1)%m = r ∨ (base+i+1)%m = m-r) :
    (shiftedPeriod m r base).testBit i = true := by
  simp only [shiftedPeriod, Nat.testBit_shiftRight, Nat.testBit_or, Bool.or_eq_true]
  rcases hr with h | h
  · exact Or.inl (by simpa only [Nat.testBit_shiftRight] using periodicRoot_marks hm hi h)
  · exact Or.inr (by simpa only [Nat.testBit_shiftRight] using periodicRoot_marks hm hi h)

end Erdos848Coverage

import Mathlib.Data.Nat.Squarefree
import CoverageRuntime

namespace Erdos848Coverage

theorem pair_covered {L x p r : ℕ} {marked : ℕ → Bool}
    (hc : checkPair L marked (p,r) = true) (hx : x ≤ L)
    (hmod : x % (p*p)=r ∨ x % (p*p)=p*p-r) : visit L marked x = true := by
  by_cases hskip : p=5 ∧ (r=7 ∨ r=18)
  · obtain ⟨rfl,hr⟩ := hskip
    rcases hr with rfl | rfl <;> rcases hmod with h | h <;>
      norm_num at h <;> simp [visit,h]
  · simp only [checkPair, hskip, ite_false, Bool.and_eq_true] at hc
    have hj : x/(p*p)<L/(p*p)+1 := Nat.lt_succ_of_le (Nat.div_le_div_right hx)
    have he := Nat.mod_add_div x (p*p)
    rw [Nat.mul_comm (p*p) (x/(p*p))] at he
    rcases hmod with hr | hr
    · simpa only [← hr, he] using (allNat_ok hc.1 hj)
    · simpa only [← hr, he] using (allNat_ok hc.2 hj)

/-- The roots and exceptional list may be formed by independent certified procedures. -/
theorem safe_of_checked_tables {L cutoff : ℕ} {small : List (ℕ × ℕ)}
    {large : List ℕ} {marked : ℕ → Bool}
    (hsmall : ∀ {p v : ℕ}, p.Prime → p ≤ cutoff → p*p ∣ v*v+1 →
      ∃ r, (p,r) ∈ small ∧ (v % (p*p)=r ∨ v % (p*p)=p*p-r))
    (hlarge : ∀ {x q : ℕ}, 1 ≤ x → x ≤ L → cutoff < q → q*q ∣ x*x+1 → x ∈ large)
    (hsmallCheck : small.all (checkPair L marked) = true)
    (hlargeCheck : large.all (visit L marked) = true)
    {x : ℕ} (hpos : 1 ≤ x) (hx : x ≤ L) (h7 : x%25 ≠ 7)
    (h18 : x%25 ≠ 18) (hm : marked x = false) : Squarefree (x*x+1) := by
  refine Nat.squarefree_iff_prime_squarefree.mpr fun p hp hd => ?_
  suffices visit L marked x = true by
    simpa [visit, Nat.not_lt.mpr hx, h7, h18, hm] using this
  by_cases hcut : p ≤ cutoff
  · obtain ⟨r,hr,hmod⟩ := hsmall hp hcut hd
    exact pair_covered (List.all_eq_true.mp hsmallCheck _ hr) hx hmod
  · exact List.all_eq_true.mp hlargeCheck _ (hlarge hpos hx (by omega) hd)

end Erdos848Coverage

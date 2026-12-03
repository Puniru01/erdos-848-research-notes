import P848DSmall13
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

namespace Small848
section

namespace Erdos848Coverage.Dense

theorem ordinary_bits_checked : ∀ i : Fin 250,
    (i.val+1) % 25 ≠ 7 → (i.val+1) % 25 ≠ 18 → ordinaryBits.testBit i.val = true := by decide +kernel

theorem entry_bit {e : Entry} {es : List Entry} {base i : Nat}
    (he : e ∈ es) (hb : (e.2.2 >>> ((base+1) % (e.1*e.1))).testBit i = true) :
    (denseMask base es).testBit i = true := by
  induction es with
  | nil => simp at he
  | cons a es ih =>
    simp only [denseMask, Nat.testBit_or, Bool.or_eq_true]
    rcases List.mem_cons.mp he with ha | ht
    · subst a
      exact Or.inl hb
    · exact Or.inr (ih ht)

theorem root_stored {p r j i : Nat} (hr : (p,r) ∈ roots) (hj : j<20000) (hi : i<250)
    (h7 : (250*j+i+1) % 25 ≠ 7) (h18 : (250*j+i+1) % 25 ≠ 18)
    (hres : (250*j+i+1) % (p*p)=r ∨ (250*j+i+1) % (p*p)=p*p-r) :
    (Masked848.decodeMask (Masked848.packedAt j)).testBit i = true := by
  obtain ⟨⟨p',r',bits⟩,he,heq⟩ := List.mem_map.mp hr
  change (p',r')=(p,r) at heq
  cases heq
  have hv := List.all_eq_true.mp periods_valid _ he
  have hs : 125 ≤ p*p ∧ bits=(periodicRoot (p*p) r ||| periodicRoot (p*p) (p*p-r)) := by
    simpa [periodsValid] using hv
  have hb : (bits >>> ((250*j+1) % (p*p))).testBit i = true := by
    simpa only [shiftedPeriod, ← hs.2] using shiftedPeriod_marks hs.1 hi hres
  have hd := entry_bit (base := 250*j) he hb
  have ho : ordinaryBits.testBit i = true :=
    ordinary_bits_checked ⟨i,hi⟩ (by change (i+1) % 25 ≠ 7; omega) (by change (i+1) % 25 ≠ 18; omega)
  have hreq : (denseMask (250*j) rows &&& ordinaryBits).testBit i = true := by
    rw [Nat.testBit_and, hd, ho]
    rfl
  have hcheck := checked_blocks hj
  change (((denseMask (250*j) rows &&& ordinaryBits) &&& Masked848.decodeMask (Masked848.packedAt j)) ==
    (denseMask (250*j) rows &&& ordinaryBits)) = true at hcheck
  have hword := congrArg (fun n : Nat => n.testBit i) (beq_iff_eq.mp hcheck)
  change (((denseMask (250*j) rows &&& ordinaryBits) &&& Masked848.decodeMask (Masked848.packedAt j)).testBit i =
    (denseMask (250*j) rows &&& ordinaryBits).testBit i) at hword
  rw [Nat.testBit_and, hreq, Bool.true_and] at hword
  exact hword

end Erdos848Coverage.Dense

end


end Small848

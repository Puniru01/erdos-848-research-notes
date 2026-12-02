import MaskRuntime848
import CoverageRuntime
import Mathlib.Data.Nat.Squarefree

namespace Erdos848Coverage

theorem occursByte_marks {p i n : ℕ} (h : occursByte p i n = true) :
    (Masked848.decodeAux p n).testBit i = true := by
  induction n generalizing p with
  | zero => simp [occursByte] at h
  | succ n ih =>
    by_cases hz : p=0
    · simp [occursByte,hz] at h
    · have h' : p%256-1=i ∨ occursByte (p >>> 8) i n = true := by
        simpa [occursByte,hz] using h
      have hn : (p==0) = false := by simpa using hz
      simp only [Masked848.decodeAux, hn, Bool.false_eq_true, ite_false,
        Nat.testBit_or, Bool.or_eq_true]
      rcases h' with hbyte | hrest
      · left
        rw [hbyte]
        simp [Nat.testBit_shiftLeft]
      · exact Or.inr (ih hrest)

end Erdos848Coverage

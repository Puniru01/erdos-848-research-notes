import MaskRuntime848
import Init.Data.List.Nat.Range

namespace Segment848

open Masked848

def setBits : Nat → Nat → List Nat → List Nat
  | 0, _, acc => acc
  | fuel + 1, mask, acc =>
    if mask == 0 then acc
    else
      let top := mask.log2
      setBits fuel (mask - (1 <<< top)) ((top + 1) :: acc)

def addOffset (ins : Step) (base : Nat) (w : Rows) (offset : Nat) : Rows := ins (base + offset) w

def runBits (ins : Step) (w : Rows) (base bits mask : Nat) : Rows :=
  (setBits bits mask []).foldl (addOffset ins base) w

private def prependIf (flag : Bool) (i : Nat) (is : List Nat) : List Nat := if flag then i :: is else is

private theorem fold_prepend (ins : Step) (base : Nat) (w : Rows) (flag : Bool) (i : Nat) (is : List Nat) :
    (prependIf flag i is).foldl (addOffset ins base) w =
      is.foldl (addOffset ins base) (markedStep ins (base + i) flag w) := by cases flag <;> rfl

private def dense6 (m : Nat) : List Nat :=
  prependIf (m.testBit 0) 1 (prependIf (m.testBit 1) 2 (prependIf (m.testBit 2) 3 (prependIf (m.testBit 3) 4 (prependIf (m.testBit 4) 5 (prependIf (m.testBit 5) 6 ([]))))))

set_option maxRecDepth 30000 in
private theorem cert6 : (List.range 64).all (fun m => decide (setBits 6 m [] = dense6 m)) = true :=
  by decide +kernel

private theorem bits6 (m : Nat) : setBits 6 (m % 2 ^ 6) [] = dense6 (m % 2 ^ 6) :=
  of_decide_eq_true ((List.all_eq_true.mp cert6) _ (List.mem_range.mpr (Nat.mod_lt m (by decide))))

private def dense10 (m : Nat) : List Nat :=
  prependIf (m.testBit 0) 1 (prependIf (m.testBit 1) 2 (prependIf (m.testBit 2) 3 (prependIf (m.testBit 3) 4 (prependIf (m.testBit 4) 5 (prependIf (m.testBit 5) 6 (prependIf (m.testBit 6) 7 (prependIf (m.testBit 7) 8 (prependIf (m.testBit 8) 9 (prependIf (m.testBit 9) 10 ([]))))))))))

set_option maxRecDepth 30000 in
private theorem cert10 : (List.range 1024).all (fun m => decide (setBits 10 m [] = dense10 m)) = true :=
  by decide +kernel

private theorem bits10 (m : Nat) : setBits 10 (m % 2 ^ 10) [] = dense10 (m % 2 ^ 10) :=
  of_decide_eq_true ((List.all_eq_true.mp cert10) _ (List.mem_range.mpr (Nat.mod_lt m (by decide))))

private def dense7 (m : Nat) : List Nat :=
  prependIf (m.testBit 0) 1 (prependIf (m.testBit 1) 2 (prependIf (m.testBit 2) 3 (prependIf (m.testBit 3) 4 (prependIf (m.testBit 4) 5 (prependIf (m.testBit 5) 6 (prependIf (m.testBit 6) 7 ([])))))))

set_option maxRecDepth 30000 in
private theorem cert7 : (List.range 128).all (fun m => decide (setBits 7 m [] = dense7 m)) = true :=
  by decide +kernel

private theorem bits7 (m : Nat) : setBits 7 (m % 2 ^ 7) [] = dense7 (m % 2 ^ 7) :=
  of_decide_eq_true ((List.all_eq_true.mp cert7) _ (List.mem_range.mpr (Nat.mod_lt m (by decide))))

def runWord (ins push place : Step) (base word : Nat) (w : Rows) : Rows :=
  let w := runBits ins w base 6 (word % 2 ^ 6)
  let w := push (base + 7) w
  let w := runBits ins w (base + 7) 10 ((word >>> 7) % 2 ^ 10)
  let w := place (base + 18) w
  runBits ins w (base + 18) 7 ((word >>> 18) % 2 ^ 7)

theorem runWord_eq (ins push place : Step) (base word : Nat) (w : Rows) :
    runWord ins push place base word w = Masked848.maskWord ins push place base word w := by
  simp only [runWord, runBits, bits6, bits10, bits7, dense6, dense10, dense7, fold_prepend,
    List.foldl_nil, Masked848.maskWord, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.add_assoc] <;> rfl

def runMask25 (ins push place : Step) (w : Rows) (base : Nat) : Nat → Nat → Rows
  | 0, _ => w
  | k + 1, mask =>
    runMask25 ins push place (runWord ins push place base (mask % 2 ^ 25) w) (base + 25) k (mask >>> 25)

theorem runMask25_eq (ins push place : Step) (w : Rows) (base k mask : Nat) :
    Segment848.runMask25 ins push place w base k mask = Masked848.runMask25 ins push place w base k mask := by
  induction k generalizing w base mask with
  | zero => rfl
  | succ n ih => simp only [Segment848.runMask25, Masked848.runMask25, runWord_eq, ih]

def runPacked (ins push place : Step) (w : Rows) (base : Nat) : List Nat → Rows
  | [] => w
  | p :: ps => Segment848.runPacked ins push place
      (Segment848.runMask25 ins push place w base 10 (decodeMask p)) (base + 250) ps

theorem runPacked_eq (ins push place : Step) (w : Rows) (base : Nat) (ps : List Nat) :
    Segment848.runPacked ins push place w base ps = Masked848.runPacked ins push place w base ps := by
  induction ps generalizing w base with
  | nil => rfl
  | cons p ps ih => simp only [Segment848.runPacked, Masked848.runPacked, runMask25_eq, ih]

end Segment848

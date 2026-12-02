import MaskRuntime848

namespace Sparse848

open Masked848

inductive Action where
  | insert (offset : Nat)
  | push (offset : Nat)
  | place (offset : Nat)
  deriving DecidableEq, BEq

def blockEventsAux : Nat → Nat → Nat → Bool → List Action
  | 0, _, _, _ => []
  | fuel + 1, packed, next, isPush =>
    if packed != 0 && (next > 250 || packed % 256 < next) then
      .insert (packed % 256) :: blockEventsAux fuel (packed >>> 8) next isPush
    else if next ≤ 250 then
      if isPush then .push next :: blockEventsAux fuel packed (next + 11) false
      else .place next :: blockEventsAux fuel packed (next + 14) true
    else []

def blockEvents (packed : Nat) : List Action := blockEventsAux 270 packed 7 true

def applyAction (ins push place : Step) (base : Nat) (w : Rows) : Action → Rows
  | .insert n => ins (base + n) w
  | .push n => push (base + n) w
  | .place n => place (base + n) w

def runBlock (ins push place : Step) (w : Rows) (base packed : Nat) : Rows :=
  (blockEvents packed).foldl (applyAction ins push place base) w

def runPacked (ins push place : Step) (w : Rows) (base : Nat) : List Nat → Rows
  | [] => w
  | p :: ps => runPacked ins push place (runBlock ins push place w base p) (base + 250) ps

end Sparse848

import EventRuntime848

namespace Sparse848

open Masked848

private def recordInsert (v : Nat) (t : Rows) : Rows := (v, []) :: t
private def recordPush (v : Nat) (t : Rows) : Rows := (v, [0]) :: t
private def recordPlace (v : Nat) (t : Rows) : Rows := (v, [0, 0]) :: t

private def evaluate (ins push place : Step) (base : Nat) (w : Rows) : Rows → Rows
  | [] => w
  | (v, []) :: t => ins (base + v) (evaluate ins push place base w t)
  | (v, [_]) :: t => push (base + v) (evaluate ins push place base w t)
  | (v, _ :: _ :: _) :: t => place (base + v) (evaluate ins push place base w t)

private theorem eval_mark (ins push place : Step) (k : Nat) (w t : Rows) (v : Nat) (b : Bool) :
    evaluate ins push place k w (markedStep recordInsert v b t) =
      markedStep ins (k + v) b (evaluate ins push place k w t) := by cases b <;> rfl

private theorem eval_push (ins push place : Step) (k : Nat) (w t : Rows) (v : Nat) :
    evaluate ins push place k w (recordPush v t) = push (k + v) (evaluate ins push place k w t) := rfl

private theorem eval_place (ins push place : Step) (k : Nat) (w t : Rows) (v : Nat) :
    evaluate ins push place k w (recordPlace v t) = place (k + v) (evaluate ins push place k w t) := rfl

private theorem eval_word (ins push place : Step) (k : Nat) (w t : Rows) (base word : Nat) :
    evaluate ins push place k w (maskWord recordInsert recordPush recordPlace base word t) =
      maskWord ins push place (k + base) word (evaluate ins push place k w t) := by
  simp only [maskWord, eval_mark, eval_push, eval_place, Nat.add_assoc]

private theorem eval_mask25 (ins push place : Step) (k : Nat) (w t : Rows) (base count mask : Nat) :
    evaluate ins push place k w (runMask25 recordInsert recordPush recordPlace t base count mask) =
      runMask25 ins push place (evaluate ins push place k w t) (k + base) count mask := by
  induction count generalizing t base mask with
  | zero => rfl
  | succ count ih => simp only [runMask25, ih, eval_word, Nat.add_assoc]

private theorem eval_action (ins push place : Step) (k : Nat) (w t : Rows) (base : Nat) (a : Action) :
    evaluate ins push place k w (applyAction recordInsert recordPush recordPlace base t a) =
      applyAction ins push place (k + base) (evaluate ins push place k w t) a := by
  cases a <;> simp only [applyAction, recordInsert, recordPush, recordPlace, evaluate, Nat.add_assoc]

private theorem eval_fold (ins push place : Step) (k : Nat) (w t : Rows) (base : Nat) (as : List Action) :
    evaluate ins push place k w (as.foldl (applyAction recordInsert recordPush recordPlace base) t) =
      as.foldl (applyAction ins push place (k + base)) (evaluate ins push place k w t) := by
  induction as generalizing t with
  | nil => rfl
  | cons a as ih => simp only [List.foldl_cons, ih, eval_action]

def blockAgrees (packed : Nat) : Bool :=
  decide (runBlock recordInsert recordPush recordPlace [] 0 packed =
    runMask25 recordInsert recordPush recordPlace [] 0 10 (decodeMask packed))

theorem runBlock_eq (ins push place : Step) (w : Rows) (base packed : Nat)
    (h : blockAgrees packed = true) :
    runBlock ins push place w base packed =
      runMask25 ins push place w base 10 (decodeMask packed) := by
  have heq := of_decide_eq_true h
  have ht := congrArg (evaluate ins push place base w) heq
  simpa only [runBlock, eval_fold, eval_mask25, Nat.add_zero, evaluate] using ht

theorem runPacked_eq (ins push place : Step) (w : Rows) (base : Nat) (ps : List Nat)
    (h : ps.all blockAgrees = true) :
    Sparse848.runPacked ins push place w base ps = Masked848.runPacked ins push place w base ps := by
  induction ps generalizing w base with
  | nil => rfl
  | cons p ps ih =>
    have hp := Bool.and_eq_true_iff.mp h
    simp only [Sparse848.runPacked, Masked848.runPacked, runBlock_eq _ _ _ _ _ _ hp.1, ih _ _ hp.2]

end Sparse848

"""Build all checkpoint statements from the original states and shared packed table."""
from pathlib import Path
import hashlib
import re

HERE = Path(__file__).resolve().parent
s = (HERE.parent / "alternatives/H1.lean").read_text(encoding="utf-8")
assert hashlib.sha256(s.encode()).hexdigest() == "c114ac22ca75d9cd26614c17c0f32881bb7267786c6efeb3b2fb7a9f1b79be11"


def span(begin, end):
    i = s.index(begin)
    return s[i:s.index(end, i)].strip()


def write(name, texts):
    (HERE / (name + ".lean")).write_text("\n\n".join(texts) + "\n", encoding="utf-8", newline="\n")


parts = ["import Init.Data.Nat.Sqrt\nimport PackedMarks848\nimport MaskRange848", "namespace MaskCheck848",
         "open Masked848", re.search(r"(?m)^def PA : Nat := .+$", s)[0],
         span("def isSqCheck ", "def fastSqSelf "), span("def fastSqPair ", "private lemma mod7_sq"),
         span("def cmp ", "def stepOth "), span("def pushNew ", "def step25 ")]
states = re.findall(r"(?m)^private (def W[0-9]+ : .+)$", s)
assert len(states) == 101
parts.extend(states)
parts.append("""def advance (i : Nat) (w : Rows) : Rows :=
  if i = 0 then
    let first := runMask25 insOth pushNew place18 w 25 9 (decodeMask (packedAt 0) >>> 25)
    runPacked insOth pushNew place18 first 250 (blocksFrom packedAt 1 199)
  else runPacked insOth pushNew place18 w (50000 * i) (blocksFrom packedAt (200 * i) 200)""")
parts.append("end MaskCheck848")
write("MaskCheckData848", parts)

def endpoint_declaration(k):
    return ("set_option maxRecDepth 200000 in\nset_option maxHeartbeats 0 in\n" +
            f"theorem endpoint{k} : advance {k - 1} W{k - 1} = W{k} := by decide +kernel")


for k in range(1, 101):
    write(f"MaskEnd{k:03}", ["import MaskCheckData848", "namespace MaskCheck848", endpoint_declaration(k),
                            f"#print axioms endpoint{k}", "end MaskCheck848"])
for batch in range(10):
    nums = list(range(10 * batch + 1, 10 * batch + 11))
    write(f"MaskBatch{batch:02}", ["import MaskCheckData848", "namespace MaskCheck848",
                                *(endpoint_declaration(k) for k in nums),
                                *(f"#print axioms endpoint{k}" for k in nums), "end MaskCheck848"])

bridge = ["import OriginalRules848\nimport MaskCheckData848", "namespace Erdos848R1H1", "open Masked848",
       "private theorem samePair (n : Nat) : MaskCheck848.fastSqPair n = fastSqPair n := rfl",
       """private theorem sameCmp (v : Nat) (xs : List Nat) : MaskCheck848.cmp v xs = cmp v xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [MaskCheck848.cmp, cmp, samePair, ih]
    cases fastSqPair (x * v + 1) <;> rfl""",
       """private theorem sameSwap (v : Nat) (xs : List Nat) (w : Rows) :
    MaskCheck848.swap18 v xs w = swap18 v xs w := by
  induction w with
  | nil => rfl
  | cons a t ih =>
    obtain ⟨e, c⟩ := a
    simp only [MaskCheck848.swap18, swap18, sameCmp, ih]
    cases swap18 v xs t with
    | mk f r => cases f <;> cases Nat.beq e 0 <;> cases cmp e xs <;> cases cmp v c <;> rfl""",
       """private theorem sameIns : MaskCheck848.insOth = insOth := by
  funext v w
  induction w with
  | nil => rfl
  | cons a t ih =>
    obtain ⟨e, c⟩ := a
    simp only [MaskCheck848.insOth, insOth, samePair, sameCmp, ih]
    cases insOth v t <;> cases Nat.beq e 0 <;> cases fastSqPair (e * v + 1) <;> cases cmp v c <;> rfl""",
       "private theorem samePush : MaskCheck848.pushNew = pushNew := rfl",
       """private theorem samePlace : MaskCheck848.place18 = place18 := by
  funext v w
  cases w with
  | nil => rfl
  | cons a t =>
    obtain ⟨e, c⟩ := a
    cases e with
    | succ e => rfl
    | zero =>
      simp only [MaskCheck848.place18, place18, sameCmp, sameSwap]
      cases swap18 v c t with
      | mk f r => cases f <;> cases cmp v c <;> rfl""",
       """def FullMaskCover : Prop :=
  ∀ j, j < 20000 → MaskCovers (fun v => Squarefree (v * v + 1)) (250 * j) 250 (decodeMask (packedAt j))""",
       """theorem advance_first (h : FullMaskCover) {w w' : Rows}
    (u : Upto 25 w) (he : MaskCheck848.advance 0 w = w') (hne : w' ≠ []) : Upto 50000 w' := by
  subst w'
  simp only [MaskCheck848.advance, if_pos rfl, sameIns, samePush, samePlace] at hne ⊢
  exact startMaskedOk (pack := packedAt) (w := w) maskedRules (fun j hj => h j hj) u hne""",
       """theorem advance_next (h : FullMaskCover) {i : Nat} {w w' : Rows}
    (h0 : i ≠ 0) (hi : i < 100) (u : Upto (50000 * i) w)
    (he : MaskCheck848.advance i w = w') (hne : w' ≠ []) : Upto (50000 * (i + 1)) w' := by
  subst w'
  simp only [MaskCheck848.advance, if_neg h0, sameIns, samePush, samePlace] at hne ⊢
  exact nextMaskedOk (pack := packedAt) (w := w) maskedRules (fun j hj => h j hj) hi u hne"""]
write("MaskAdvance848", bridge + ["#print axioms advance_next", "end Erdos848R1H1"])
imports = ["import MaskAdvance848", *(f"import MaskBatch{k:02}" for k in range(10))]
out = ["\n".join(imports), "namespace Erdos848R1H1"]
lines = ["theorem allSmall_masked (h : FullMaskCover) : ∀ N ≤ 5000000, ColoringOK N := by",
         "  have u0 : Upto 25 MaskCheck848.W0 := start",
         "  have u1 := advance_first h u0 MaskCheck848.endpoint1 (List.cons_ne_nil _ _)"]
for k in range(2, 101):
    lines.append(f"  have u{k} := advance_next h (i := {k - 1}) (by decide) (by decide) u{k - 1} MaskCheck848.endpoint{k} (List.cons_ne_nil _ _)")
lines.append("  exact u100.2")
out.extend(["\n".join(lines), "#print axioms allSmall_masked", "end Erdos848R1H1"])
write("MaskPrefix848", out)

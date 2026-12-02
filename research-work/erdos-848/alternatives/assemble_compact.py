"""Assemble the nine published proof sources. No missing theorem is postulated."""
import argparse
import hashlib
import importlib.util
import json
from pathlib import Path
import re


HERE = Path(__file__).resolve().parent
UPSTREAM = HERE / "compact-upstream"
CHECKOUT = HERE.parents[1] / "erdos-848-checkout"
REVISION = "fafcc65e3c617d3fb267f3ccb68e9efdf6c6c1d9"
ROOT = "Erdos848.erdos_848.R1"
TAIL = ROOT + ".H2.R1"
HIGH = TAIL + ".H2.R1"
REDUCTIONS = [ROOT, TAIL, HIGH]
LEAVES = {"Small": ROOT + ".H1", "Middle": TAIL + ".H1",
          **{f"High{i}": HIGH + f".H{i}" for i in range(1, 5)}}
HEADER = """-- Adapted for the Goldbach desk from the Left to Solve project.
-- Source: github.com/lefttosolve2/open-math-agents
-- Commit: fafcc65e3c617d3fb267f3ccb68e9efdf6c6c1d9
-- Copyright 2026 Guillaume Baud and the Left to Solve contributors.
-- SPDX-License-Identifier: Apache-2.0
-- R1 reductions and proofs contributed by marcusbuffett, zzzfu411,
-- minimumnz, wtho704, wezn, mattdorman and the contributors credited upstream.
-- Includes adaptations of Deldor14's unitary-divisor sieve (PR 8925) and
-- MacchaCat/erdos848 at 99b8d9bf40fdd090a2a117328c5707ca21ec748e.
-- Uses mathematical work by Alex Chengyu Li and Mehtaab Sawhney.
-- The upstream sieve credits Raymond Jung, Claude Opus 4.5, GPT-5.2 Pro/xHigh,
-- Gemini 3.0 and Aristotle. See the pinned sources for individual credits.
-- Apache-2.0. This version combines files, isolates names, and connects
-- the positive closed interval to the published range convention.
"""

PRELUDE = """namespace Erdos848

def NonSquarefreeProductProp (A : Finset ℕ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ¬ Squarefree (a * b + 1)

def A₇ (N : ℕ) : Finset ℕ :=
  (Finset.range N).filter fun n => n % 25 = 7

def Erdos848For (N : ℕ) : Prop :=
  ∀ A : Finset ℕ, A ⊆ Finset.range N → NonSquarefreeProductProp A →
    A.card ≤ (A₇ N).card

end Erdos848
"""

FINAL = """namespace Erdos848Desk

theorem upper_bound (N : ℕ) (A : Finset ℕ) (hA : A ⊆ Finset.Icc 1 N)
    (h : ∀ a ∈ A, ∀ b ∈ A, ¬ Squarefree (a * b + 1)) :
    A.card ≤ ((Finset.Icc 1 N).filter fun x => Nat.mod x 25 = 7).card := by
  have hRange : A ⊆ Finset.range (N + 1) := by
    intro x hx
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp (hA hx)).2)
  have hSet : Erdos848.A₇ (N + 1) =
      (Finset.Icc 1 N).filter (fun x => Nat.mod x 25 = 7) := by
    ext x
    simp only [Erdos848.A₇, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    change (x < N + 1 ∧ x % 25 = 7) ↔ (1 ≤ x ∧ x ≤ N) ∧ x % 25 = 7
    omega
  rw [← hSet]
  exact OMA.R_Erdos848_erdos_848_R1.main Small848.OMA.solution
    (OMA.R_Erdos848_erdos_848_R1_H2_R1.main Middle848.OMA.solution
      (OMA.R_Erdos848_erdos_848_R1_H2_R1_H2_R1.main
        High1848.OMA.solution High2848.OMA.solution
        High3848.OMA.solution High4848.OMA.solution)) (N + 1) A hRange h

theorem proposed_target :
    ∀ N : ℕ,
      let R := (Finset.Icc 1 N).filter fun n => Nat.mod n 25 = 7
      (∀ a ∈ R, ∀ b ∈ R, ¬ Squarefree (a * b + 1)) ∧
        ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N →
          (∀ a ∈ A, ∀ b ∈ A, ¬ Squarefree (a * b + 1)) → A.card ≤ R.card := by
  exact Erdos848Answer.proposed_target_of_upper_bound
    (fun N A hA => upper_bound N A hA.1 hA.2)

end Erdos848Desk
"""

def drop_comments(text):
    """The pinned proof bodies have no string literals. Preserve layout and token boundaries."""
    out = []
    level = 0
    pos = 0
    while pos < len(text):
        c = text[pos]
        if text.startswith("/-", pos):
            level += 1
            out.append(" ")
            pos += 2
        elif level and text.startswith("-/", pos):
            level -= 1
            pos += 2
        elif not level and text.startswith("--", pos):
            end = text.find("\n", pos)
            pos = len(text) if end < 0 else end
        else:
            if not level or c == "\n":
                if not level and c == '"':
                    raise ValueError("Unexpected string in Lean body. Manual review required.")
                out.append(c)
            pos += 1
    if level:
        raise ValueError("Unterminated block comment")
    return re.sub(r"\n(?:[ \t]*\n){2,}", "\n\n", "".join(out)).strip()


def ordinary_mods(text):
    """Desugar the compact natural-number remainders in the three original files."""
    text = re.sub(r"\brep x%(25|4|2)\b", r"(Nat.mod (rep x) \1)", text)
    if not re.search(r"[^\s]%", text):
        return text
    pattern = re.compile(r"(?P<var>(?<![\w'])[\w']+|\))%(?P<mod>\d+|q)\b")
    while m := pattern.search(text):
        start = m.start()
        left = m["var"]
        if left == ")":
            depth = 1
            while depth and start:
                start -= 1
                depth += (text[start] == ")") - (text[start] == "(")
            if depth:
                raise ValueError("Unbalanced left operand")
            left = text[start:m.start() + 1]
        text = text[:start] + f"(Nat.mod {left} {m['mod']})" + text[m.end():]
    return text


def read_part(group, name, overrides, blobs):
    path = f"{group}/{name}.lean"
    source = (UPSTREAM / path).read_bytes()
    oid = hashlib.sha1(b"blob " + str(len(source)).encode() + b"\0" + source).hexdigest()
    if oid != blobs[path]:
        raise ValueError("Mismatched upstream object for " + path)
    custom = overrides / path
    if not custom.is_file():
        custom = overrides / (name + ".lean")
    if custom.is_file():
        source = custom.read_bytes()
    text = source.decode("utf-8").replace("\r\n", "\n")
    text = re.sub(r"(?m)^import [^\n]*\n", "", text)
    text = drop_comments(text)
    if name == ROOT:
        text = text.replace("type_of% @Erdos848.erdos_848", "(∀ n : ℕ, Erdos848For n)")
    return ordinary_mods(text)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, default=HERE / "candidate")
    parser.add_argument("--overrides", type=Path, default=HERE / "overrides-436",
                        help="Optional source replacements grouped like compact-upstream or stored by filename")
    args = parser.parse_args()
    args.out.mkdir(parents=True, exist_ok=True)
    blobs = json.loads((UPSTREAM / "blobs.json").read_text(encoding="utf-8"))
    assembly = []
    for name in REDUCTIONS:
        body = read_part("reductions", name, args.overrides, blobs)
        assembly.append("section\n\n" + body + "\n\nend")
    basis = PRELUDE + "\n" + "\n\n".join(assembly)
    chunks = {}
    for label, name in LEAVES.items():
        body = read_part("proofs", name, args.overrides, blobs)
        chunks[label] = f"namespace {label}848\n\n{body}\n\nend {label}848"
    ref = (HERE.parent / "ReferenceClass.lean").read_text(encoding="utf-8")
    ref = drop_comments(re.sub(r"(?m)^(?:import |#print axioms )[^\n]*\n", "", ref))
    tail = ref + "\n\n" + FINAL
    text = "\n\n".join(["import Mathlib", HEADER, basis, *chunks.values(), tail]).strip()+"\n"
    guard_script = CHECKOUT / "tools/goldbach.py"
    spec = importlib.util.spec_from_file_location("desk_guard", guard_script)
    guard = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(guard)
    guard.local_check_proof(text.encode(), {"imports": []}, CHECKOUT)
    for filename, contents in [("Candidate848", text), ("Basis848", "import Mathlib\n\n" + basis),
                              *((k + "848", "import Basis848\n\n" + v) for k, v in chunks.items()),
                              ("Final848", "".join("import " + k + "848\n" for k in chunks) + "\n" + tail)]:
        (args.out / (filename + ".lean")).write_bytes((contents.rstrip()+"\n").encode())
    print("Official lexical guard passed.", len(text.encode()), "bytes,", hashlib.sha256(text.encode()).hexdigest())


if __name__ == "__main__":
    main()

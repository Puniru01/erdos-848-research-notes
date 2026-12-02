"""Generate the compact certificate words and the original checkpoint comparison."""
import argparse
import hashlib
import json
import re
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
LIMIT = 5_000_000
WIDTH = 250


def all_words():
    data = json.loads((ROOT / "compact-prefix/diagonal-5000000-100000-witnesses.json").read_text())
    marks = bytearray(LIMIT + 1)
    for prime, root in data["small_p_and_root"]:
        square = prime * prime
        assert 0 < root < square - root and (root * root + 1) % square == 0
        for first in (root, square - root):
            if first <= LIMIT:
                marks[first::square] = b"\1" * ((LIMIT - first) // square + 1)
    for k, x, q in data["large_k_v_q"]:
        assert 1 <= x <= LIMIT and k * q * q == x * x + 1
        marks[x] = 1
    counts = []
    packed = []
    for start in range(0, LIMIT, WIDTH):
        offsets = bytes(i for i in range(1, WIDTH + 1) if i % 25 not in (7, 18) and marks[start + i])
        packed.append(int.from_bytes(offsets, "little"))
        counts.append(len(offsets))
    assert sum(marks) == 525808 and sum(counts) == 125808
    return packed, counts, hashlib.sha256(marks).hexdigest()


def lean_words(values):
    return "[" + ",".join(hex(n) if n else "0" for n in values) + "]"


def emit_table(words):
    terms = ["import Init.Data.List.Basic", "namespace Masked848"]
    for j in range(20):
        groups = []
        for k in range(10):
            start = 1000 * j + 100 * k
            groups.append("[" + ",\n".join(lean_words(words[t:t + 10]) for t in range(start, start + 100, 10)) + "]")
        terms.append(f"def packedChunk{j} : List (List (List Nat)) :=\n[" + ",\n".join(groups) + "]")
    names = ", ".join(f"packedChunk{j}" for j in range(20))
    terms.append(f"def packedChunks : List (List (List (List Nat))) := [{names}]")
    terms.append("""def packedAt (j : Nat) : Nat :=
  let chunk := packedChunks.getD (j / 1000) []
  let hundreds := chunk.getD (j / 100 % 10) []
  let tens := hundreds.getD (j / 10 % 10) []
  tens.getD (j % 10) 0""")
    terms.append("end Masked848")
    (HERE / "PackedMarks848.lean").write_text("\n\n".join(terms) + "\n", encoding="utf-8", newline="\n")


def emit_check(words, checkpoint):
    h1 = (ROOT / "alternatives/H1.lean").read_text(encoding="utf-8")
    assert hashlib.sha256(h1.encode()).hexdigest() == "c114ac22ca75d9cd26614c17c0f32881bb7267786c6efeb3b2fb7a9f1b79be11"
    def span(begin, end):
        i = h1.index(begin)
        return h1[i:h1.index(end, i)].strip()
    def line(pattern):
        return re.search(pattern, h1, flags=re.MULTILINE)[0]
    start = 50000 * (checkpoint - 1)
    group = start // WIDTH
    blocks = words[group:group + 200]
    terms = ["import Init.Data.Nat.Sqrt\nimport MaskRuntime848", "namespace MaskCheckpoint848", "open Masked848",
             line(r"^def PA : Nat := .+$"), span("def isSqCheck ", "def fastSqSelf "),
             span("def fastSqPair ", "private lemma mod7_sq"), span("def cmp ", "def stepOth "),
             span("def pushNew ", "def step25 "),
             line(rf"^private def W{checkpoint - 1} : .+$"), line(rf"^private def W{checkpoint} : .+$")]
    if checkpoint == 1:
        terms.append(f"private def first : Nat := {hex(blocks[0])}")
        initial = "runMask25 insOth pushNew place18 W0 25 9 (decodeMask first >>> 25)"
        terms.append("private def initial : Rows := " + initial)
        blocks, start = blocks[1:], 250
    else:
        terms.append(f"private def initial : Rows := W{checkpoint - 1}")
    terms.append("private def words : List Nat :=\n" + lean_words(blocks))
    terms += ["set_option maxRecDepth 200000 in\nset_option maxHeartbeats 0 in\n" +
              f"theorem check{checkpoint} : runPacked insOth pushNew place18 initial {start} words = W{checkpoint} := by decide +kernel",
              f"#print axioms check{checkpoint}", "end MaskCheckpoint848"]
    name = HERE / f"MaskedCheckpoint{checkpoint:03d}.lean"
    name.write_text("\n\n".join(terms) + "\n", encoding="utf-8", newline="\n")
    return name


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--checkpoint", type=int, choices=range(1, 101), default=50)
    parser.add_argument("--table", action="store_true")
    args = parser.parse_args()
    words, counts, digest = all_words()
    if args.table:
        emit_table(words)
    p = emit_check(words, args.checkpoint)
    i = (args.checkpoint - 1) * 200
    print(json.dumps({"checkpoint": args.checkpoint, "written": p.name,
                      "ordinary_marks_in_checkpoint": sum(counts[i:i + 200]),
                      "total_ordinary_marks": sum(counts), "max_marks_in_250": max(counts),
                      "byte_mask_sha256": digest}, indent=2))

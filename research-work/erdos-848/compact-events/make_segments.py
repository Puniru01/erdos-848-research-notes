"""Generate three small finite comparison lemmas and the same real checkpoint benchmark."""
from pathlib import Path
import importlib.util

here = Path(__file__).resolve().parent
parts = ['''import MaskRuntime848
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
''']
for n in (6, 10, 7):
    dense = '[]'
    for i in reversed(range(n)):
        dense = f'prependIf (m.testBit {i}) {i+1} ({dense})'
    parts.append(f'''private def dense{n} (m : Nat) : List Nat :=
  {dense}

set_option maxRecDepth 30000 in
private theorem cert{n} : (List.range {2**n}).all (fun m => decide (setBits {n} m [] = dense{n} m)) = true :=
  by decide +kernel

private theorem bits{n} (m : Nat) : setBits {n} (m % 2 ^ {n}) [] = dense{n} (m % 2 ^ {n}) :=
  of_decide_eq_true ((List.all_eq_true.mp cert{n}) _ (List.mem_range.mpr (Nat.mod_lt m (by decide))))
''')
parts.append('''def runWord (ins push place : Step) (base word : Nat) (w : Rows) : Rows :=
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
''')
seg_src = '\n'.join(parts)
checkout = here.parents[1]/'erdos-848-checkout'
spec = importlib.util.spec_from_file_location('desk_guard', checkout/'tools/goldbach.py')
guard = importlib.util.module_from_spec(spec)
spec.loader.exec_module(guard)
inline = '\n'.join(x for x in seg_src.splitlines() if not x.startswith('import '))
guard.local_check_proof(('import Mathlib\n'+inline).encode(), {'imports': []}, checkout)
(here/'Segment848.lean').write_bytes(seg_src.encode())
ref = (here.parent/'compact-mask/MaskedCheckpoint050.lean').read_text(encoding='utf8')
(here/'DenseControlCheckpoint050.lean').write_bytes(ref.encode())
start = ref.index('theorem check50 : ')
stop = ref.index('\n\n#print axioms', start)
assert 'runPacked insOth pushNew place18 initial 2450000 words = W50' in ref[start:stop]
pr = '''theorem check50 : Masked848.runPacked insOth pushNew place18 initial 2450000 words = W50 := by
  rw [← Segment848.runPacked_eq]
  decide +kernel'''
text = (ref[:start]+pr+ref[stop:]).replace('import MaskRuntime848','import Segment848')
(here/'SegmentsCheckpoint050.lean').write_bytes(text.encode())

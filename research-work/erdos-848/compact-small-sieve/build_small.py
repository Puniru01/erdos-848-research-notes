"""Generate the Lean root table and audited coverage certificates for p <= 100000."""
import argparse
import hashlib
import importlib.util
import json
from math import isqrt
from pathlib import Path
from textwrap import dedent, indent


here = Path(__file__).resolve().parent
up = here.parent / 'alternatives/compact-upstream/proofs'
lhs = (up / 'Erdos848.erdos_848.R1.H2.R1.H1.lean').read_text(encoding='utf-8')
diag = lhs.split('private lemma diag_two_roots_mod_psq', 1)[1]
middle = diag[diag.index('    have hdivZ'):diag.index('  · exact ⟨0, 0, fun a ha')]
roots = '''theorem two_roots_mod {p a₀ a : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (ha₀ : p * p ∣ a₀ * a₀ + 1) (ha : p * p ∣ a * a + 1) :
    a % (p * p) = a₀ % (p * p) ∨
      a % (p * p) = (p * p - a₀ % (p * p)) % (p * p) := by
  have hpp : 0 < p * p := Nat.mul_pos hp.pos hp.pos
''' + indent(dedent(middle), '  ').rstrip()
small = (up / 'Erdos848.erdos_848.R1.H1.lean').read_text(encoding='utf-8')
mod_four = small[small.index('private lemma not_four_dvd_sq_add_one'):small.index('lemma fastSqSelf_sound')].rstrip()


def data(roots):
    primes = []
    codes = []
    for p in range(5, 100002, 4):
        divisor = next((j for j in range(3, isqrt(p) + 1, 2) if p % j == 0), None)
        if divisor is not None:
            codes.append(divisor)
        else:
            if p not in roots:
                raise ValueError(f'Missing prime {p}')
            r = roots[p]
            if not (p <= r < p*p and (r*r + 1) % (p*p) == 0):
                raise ValueError(f'Invalid residue for {p}')
            primes.append(p)
            codes.append(r)
    assert len(codes) == 25000 and len(primes) == 4783 and primes == list(roots)
    terms = []
    proofs = []
    names = []
    for idx in range(100):
        name = f'block{idx:02d}'
        val = codes[250*idx:250*(idx+1)]
        terms.append(f'private def {name} : List ℕ := [\n  ' + ',\n  '.join(
            ', '.join(map(str, val[k:k+12])) for k in range(0, len(val), 12)) + ']')
        terms.append(f'set_option maxRecDepth 4000 in\nprivate theorem {name}_ok : '
                     f'rowsOK {5 + 1000*idx} {name} = true := by decide +kernel')
        names.append(name)
        proofs.extend(('rfl', name + '_ok'))
    terms.append('private def blocks : List (List ℕ) := [\n  ' + ',\n  '.join(
        ', '.join(names[i:i+10]) for i in range(0, 100, 10)) + ']')
    terms.append('private theorem blocks_length : blocks.length = 100 := rfl')
    terms.append('set_option maxRecDepth 4000 in\nprivate theorem blocks_valid : blocksOK 5 blocks :=\n  ⟨'
                 + ',\n   '.join(', '.join(proofs[i:i+10]) for i in range(0, len(proofs), 10))
                 + ', trivial⟩')
    return '\n\n'.join(terms)


parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--output', type=Path, default=here/'SmallSieve848.lean')
args = parser.parse_args()
records = json.loads((here.parent/'compact-prefix/diagonal-5000000-100000-witnesses.json').read_text())['small_p_and_root']
assert len(records) == len(dict(records))
source = (here/'Interface.lean.in').read_text(encoding='utf-8')
source = source.replace('__ROOTS_LEMMA__', roots).replace('__MOD_FOUR__', mod_four)
source = source.replace('__DATA__', data(dict(records)))
checkout = here.parents[1]/'erdos-848-checkout'
spec = importlib.util.spec_from_file_location('desk_guard', checkout/'tools/goldbach.py')
guard = importlib.util.module_from_spec(spec)
spec.loader.exec_module(guard)
guard.local_check_proof(source.encode(), {'imports': []}, checkout)
args.output.write_bytes(source.encode())
print(len(records), 'prime rows, 25000 checked entries;', len(source.encode()), 'bytes;', hashlib.sha256(source.encode()).hexdigest())

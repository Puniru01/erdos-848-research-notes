"""Generate bounded diagonal weight certificates; never edit canonical source."""
from pathlib import Path
import json
import hashlib
import math

folder = Path(__file__).resolve().parent
baseline = (folder/'DiagWeightOriginal.lean').read_text(encoding='utf8')
prefix = baseline[:baseline.index('private lemma diag_weight_120_le')]

def weight(d):
    if not (2 <= d < 14400): return 0
    if any(d % (q*q) == 0 for q in range(2, math.isqrt(d)+1)): return 0
    if d % 4 not in (1,2): return 0
    if any(d % q == 0 for q in [3,7,11,19,23,31,43,47,59,67,71,79,83,103,107]): return 0
    for cutoff,band in [(3600,1),(900,2),(225,3),(57,4),(15,5),(4,6)]:
        if cutoff <= d: return band
    return 7

values = [sum(map(weight,range(900*i,900*(i+1)))) for i in range(16)]
assert sum(values) == 3744
generic = '''private def diagWeightRange (start len : ℕ) : ℕ :=
  ((List.range' start len).filter isDiagAdmissible120 |>.map diagBands120).sum

private lemma diagWeightRange_add (start a b : ℕ) :
    diagWeightRange start (a+b) = diagWeightRange start a + diagWeightRange (start+a) b := by
  unfold diagWeightRange
  rw [← List.range'_append_1, List.filter_append, List.map_append, List.sum_append]

private def diagWeightTree : ℕ → ℕ → ℕ
  | 0, start => diagWeightRange start 900
  | k+1, start => diagWeightTree k start + diagWeightTree k (start + 900 * 2^k)

private lemma diagWeightTree_eq (k start : ℕ) :
    diagWeightTree k start = diagWeightRange start (900 * 2^k) := by
  induction k generalizing start with
  | zero => simp only [diagWeightTree, pow_zero, Nat.mul_one]
  | succ k ih =>
    have hlen : 900 * 2^(k+1) = 900 * 2^k + 900 * 2^k := by omega
    rw [diagWeightTree, ih, ih, ← diagWeightRange_add, hlen]

'''
certs = ''
for i,value in enumerate(values):
    certs += f'''private lemma diagWeightChunk_{i} : diagWeightRange {900*i} 900 = {value} := by
  decide +kernel

'''
final = '''private lemma diag_weight_120_le :
    ((List.range 14400).filter isDiagAdmissible120 |>.map diagBands120).sum ≤ 3744 := by
  have h : diagWeightTree 4 0 = 3744 := by
    simp only [diagWeightTree]
    norm_num only [''' + ', '.join('diagWeightChunk_'+str(i) for i in range(16)) + ''']
  have hlen : 900 * 2^4 = 14400 := by decide
  rw [diagWeightTree_eq, hlen] at h
  change diagWeightRange 0 14400 ≤ 3744
  exact h.le

end DiagWeightDiagnostic
'''
# range = range' zero is propositional; use explicit rewrite rather than rely on defeq.
final = final.replace('  change diagWeightRange 0 14400 ≤ 3744',
                      "  rw [List.range_eq_range']\n  change diagWeightRange 0 14400 ≤ 3744")
text = 'import Mathlib\n' + prefix[prefix.index('\nnamespace DiagWeightDiagnostic'):] + generic + certs + final
out=folder/'DiagWeightChunkV1.lean'
assert not out.exists()
out.write_bytes(text.encode('utf8'))
(folder/'diag-weight-chunks-v1.json').write_text(json.dumps({'values':values,'sum':sum(values),
    'source_sha256':hashlib.sha256(out.read_bytes()).hexdigest(),
    'status':'Uncompiled; integer values independently recomputed in Python.'},indent=2)+'\n',encoding='utf8')
print(json.dumps({'values':values,'bytes':len(out.read_bytes())}))

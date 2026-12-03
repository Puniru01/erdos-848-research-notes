"""Prepare explicit small certificates with generic assembly (unmerged)."""
from pathlib import Path
import json
import hashlib

folder=Path(__file__).resolve().parent
base=(folder/'DiagWeightOriginal.lean').read_text(encoding='utf8')
prefix=base[:base.index('private lemma diag_weight_120_le')]
values=json.loads((folder/'diag-weight-chunks-v1.json').read_text())['values']
text='import Mathlib\n'+prefix[prefix.index('\nnamespace DiagWeightDiagnostic'):]
text+='''private def diagWeightRange (start len : ℕ) : ℕ :=
  ((List.range' start len).filter isDiagAdmissible120 |>.map diagBands120).sum

private lemma diagWeightRange_add (start a b : ℕ) :
    diagWeightRange start (a+b) = diagWeightRange start a + diagWeightRange (start+a) b := by
  unfold diagWeightRange
  rw [← List.range'_append_1, List.filter_append, List.map_append, List.sum_append]

private lemma diagWeightRange_add_le (start a b c d : ℕ)
    (ha : diagWeightRange start a ≤ c) (hb : diagWeightRange (start+a) b ≤ d) :
    diagWeightRange start (a+b) ≤ c+d :=
  (diagWeightRange_add start a b).le.trans (Nat.add_le_add ha hb)

private lemma diagWeightRange_to_range (n c : ℕ) (h : diagWeightRange 0 n ≤ c) :
    ((List.range n).filter isDiagAdmissible120 |>.map diagBands120).sum ≤ c := by
  have heq := congrArg
    (fun L : List ℕ => ((L.filter isDiagAdmissible120).map diagBands120).sum)
    (List.range_eq_range' (n := n))
  exact heq.le.trans h

'''
nodes=[]
for i,value in enumerate(values):
    name=f'diagWeightChunk_{i}'
    text+=f'''private lemma {name} : diagWeightRange {900*i} 900 ≤ {value} := by
  decide +kernel

'''
    nodes.append((900*i,900,value,name))
for level in range(1,5):
    nextnodes=[]
    for i in range(0,len(nodes),2):
        start,a,c,left=nodes[i]
        rightstart,b,d,right=nodes[i+1]
        assert rightstart == start+a
        name=f'diagWeightNode_{level}_{i//2}'
        text+=f'''private lemma {name} : diagWeightRange {start} {a+b} ≤ {c+d} :=
  diagWeightRange_add_le {start} {a} {b} {c} {d} {left} {right}

'''
        nextnodes.append((start,a+b,c+d,name))
    nodes=nextnodes
assert nodes[0][:3]==(0,14400,3744)
text+='''private lemma diag_weight_120_le :
    ((List.range 14400).filter isDiagAdmissible120 |>.map diagBands120).sum ≤ 3744 := by
  exact diagWeightRange_to_range 14400 3744 diagWeightNode_4_0

end DiagWeightDiagnostic
'''
out=folder/'DiagWeightChunkV2.lean'
assert not out.exists()
out.write_bytes(text.encode('utf8'))
print(json.dumps({'source_sha256':hashlib.sha256(out.read_bytes()).hexdigest(),'bytes':len(out.read_bytes())}))

"""Independent integer audit of all middle QR certificates; no Lean-pass claim."""
import json
import re
import time
from pathlib import Path

folder=Path(__file__).resolve().parent
source=folder.parents[2]/'research-work/erdos-848-checkout/lean/Conjectures/Erdos/P848.lean'
text=source.read_text(encoding='utf8').split('namespace Middle848\n',1)[1]
pattern=re.compile(r'private lemma (cert_\w+) :\s*checkQRTree (\d+) \[([\d, ]+)\] \(fun ([^\n]+?)\) (\d+) (\d+)\s*\[([\d, ]+)\] (\d+) 0 ([^\n]+?) = true := by decide \+kernel')
rows=[]
start=time.monotonic()
for match in pattern.finditer(text):
    name,n,tail,weight,mult,bound,qs,initial,darg=match.groups()
    n,mult,bound=map(int,(n,mult,bound))
    tail=[int(x) for x in tail.split(',')]
    qs=[int(x) for x in qs.split(',')]
    cap=2304 if '_48' in darg else 1600
    ds=[d for d in range(1,cap+1) if all(d%(k*k) for k in range(2,__import__('math').isqrt(d)+1))]
    if 'D_mod25_' in darg: ds=[d for d in ds if d%5 in (2,3)]
    if 'd % 2 == 1' in darg: ds=[d for d in ds if d%2==1]
    if 'd % 4 == 1' in darg: ds=[d for d in ds if d%4==1]
    if 'd % 3 == 1' in darg: ds=[d for d in ds if d%3==1]
    def w(d):
        if weight.strip()=='_ => 1': return 1
        a=re.fullmatch(r'd => 1 \+ (40|48) / (\(2 \* d\)|d)',weight.strip())
        assert a,weight
        return 1+int(a[1])//(2*d if a[2].startswith('(') else d)
    counts=[0,0]
    def visit(i,prod,k,ds):
        if i==len(qs):
            counts[0]+=1
            rem=n//prod;t=0
            for q in tail:
                if q>rem: break
                t+=1;rem//=q
            return mult*(2**(k+t))*sum(w(d) for d in ds)
        q=qs[i]
        a=visit(i+1,prod,k,ds)
        if prod*q>=n: return a
        counts[1]+=len(ds)
        keep=[d for d in ds if (d%2==1 if q==2 else d%q!=0 and pow(d%q,(q-1)//2,q)==1)]
        return max(a,visit(i+1,prod*q,k+1,keep))
    maximum=visit(0,int(initial),0,ds)
    rows.append(dict(name=name,maximum=maximum,bound=bound,passed=maximum<=bound,leaves=counts[0],filter_entries=counts[1]))
assert len(rows)==21,len(rows)
record=dict(scope=__doc__,elapsed_seconds=round(time.monotonic()-start,2),certificates=rows)
(folder/'all-qr-integer-audit.json').write_text(json.dumps(record,indent=2)+'\n',encoding='utf8')
print('Integer-only audit:',len(rows),'certificates,',sum(r['passed'] for r in rows),'pass,',record['elapsed_seconds'],'seconds')

"""Prepare theta rewrite diagnostics; no change to the official submitted source."""
from pathlib import Path
import hashlib
import json
import re

folder=Path(__file__).resolve().parent
workspace=folder.parents[2]
source=workspace/'research-work/erdos-848-checkout/lean/Conjectures/Erdos/P848.lean'
data=source.read_bytes()
assert hashlib.sha256(data).hexdigest()=='27aff5257c427ef54088bddc248345941cac8d33a5deaefd8a598f4eadf247db'
src=data.decode('utf8')
mid=src.split('namespace Middle848\n',1)[1].split('\nend Middle848',1)[0]
matches=list(re.finditer(r'(?m)^(?:(?:set_option [^\n]*\n)+)?(?:private )?(?:lemma|theorem|def|abbrev|structure) (\S+)',mid))
frames={m[1]:(m.start(),mid[m.start():matches[i+1].start() if i+1<len(matches) else len(mid)]) for i,m in enumerate(matches)}
old=frames['theta_32768_ge'][1]
a=old.index('  have h1 :')
b=old.index('  calc (185835 : ℝ)',a)
oldh1=old[a:b]
header=oldh1[:oldh1.index(' := by')+len(' := by')]
zero=oldh1[oldh1.index('    have hzero :'):oldh1.index('    rw [hzero, add_zero]')]
goodbody=oldh1[oldh1.index('    apply Finset.sum_congr rfl'):].strip('\n')
goodbody='\n'.join('  '+line for line in goodbody.splitlines())
domain='(Finset.Ico 0 32768)'
pred='(fun x => isPrimeCand32k x = true ∧ x ≤ 32760)'
good=f'{domain}.filter {pred}'
bad=f'{domain}.filter (fun x => ¬ (isPrimeCand32k x = true ∧ x ≤ 32760))'
gs=f'(∑ x ∈ {good}, (statsStep x).2.2)'
bs=f'(∑ x ∈ {bad}, (statsStep x).2.2)'
gl=f'(∑ x ∈ {good}, log2Quarter x)'
alls=f'(∑ x ∈ {domain}, (statsStep x).2.2)'
newh1=header+'\n    apply hsum.symm.trans\n'+zero
newh1+=f'    have hgood : {gs} = {gl} := by\n'+goodbody+'\n'
newh1+=f'''    calc
      {alls} = {gs} + {bs} :=
        (Finset.sum_filter_add_sum_filter_not {domain} {pred}
          (fun x => (statsStep x).2.2)).symm
      _ = {gs} + 0 := congrArg (fun z : ℕ => {gs} + z) hzero
      _ = {gs} := Nat.add_zero _
      _ = {gl} := hgood
'''
fixed=old[:a]+newh1+old[b:]
line=':= by rw [← h1]; norm_num'
assert fixed.count(line)==1
fixed=fixed.replace(line,':= by\n        exact congrArg (fun z : ℕ => (z : ℝ) * Real.log 2) h1')
a=fixed.index('    _ = ∑ x ∈ (Finset.Ico 0 32768).filter')
b=fixed.index('    _ ≤ ∑ x ∈',a)
fixed=fixed[:a]+f'''    _ = (∑ x ∈ {good}, (log2Quarter x : ℝ)) * Real.log 2 :=
      congrArg (fun z : ℝ => z * Real.log 2) (Nat.cast_sum ({good}) log2Quarter)
    _ = ∑ x ∈ {good}, (log2Quarter x : ℝ) * Real.log 2 :=
      Finset.sum_mul ({good}) (fun x => (log2Quarter x : ℝ)) (Real.log 2)
'''+fixed[b:]
candidate=src.replace(old,fixed)
(folder/'P848-theta-trans-candidate.lean').write_bytes(candidate.encode('utf8'))

def conditional(block):
    block=block.replace('private lemma theta_32768_ge :',
        'private lemma theta_32768_ge (hstats : statsPow2 15 0 = (3512, 1746, 185835)) :')
    assert block.count('rw [stats_p15_0] at h')==1
    return block.replace('rw [stats_p15_0] at h','rw [hstats] at h')

for name,block in [('ThetaRewriteBaseline',conditional(old)),('ThetaRewriteTrans',conditional(fixed))]:
    local=dict(frames)
    local['theta_32768_ge']=(frames['theta_32768_ge'][0],block)
    needed={'theta_32768_ge'}
    todo=list(needed)
    while todo:
        current=todo.pop()
        position,text=local[current]
        for dep,(p,t) in local.items():
            if p<position and dep not in needed and re.search(r"(?<![\w'])"+re.escape(dep)+r"(?![\w'])",text):
                needed.add(dep);todo.append(dep)
    assert not any(n.startswith('stats_p') for n in needed)
    text='import P848DBase\n\nnamespace Middle848\nopen scoped BigOperators Finset Nat.Prime\nnamespace OMA.P_Erdos848_R1_H2_R1_H1\nopen Finset\n\n'
    text+='\n'.join(t for n,(p,t) in local.items() if n in needed)
    text+='\nend OMA.P_Erdos848_R1_H2_R1_H1\nend Middle848\n'
    out=folder/'modular'/f'{name}.lean'
    out.write_bytes(text.encode('utf8'))
    print(name,len(text.encode('utf8')),'bytes;',len(needed),'declarations')
(folder/'theta-trans-scope.json').write_text(json.dumps(dict(
    scope='Conditional theta diagnostics with the exact statsPow2 value as explicit parameter; all other executable definitions and proofs retained. The value was proved in the incremental prefix. Not a whole submitted-file pass.',
    source_sha256=hashlib.sha256(data).hexdigest(),
    candidate_sha256=hashlib.sha256(candidate.encode('utf8')).hexdigest(),
    actual_source_changed=False),indent=2)+'\n',encoding='utf8')

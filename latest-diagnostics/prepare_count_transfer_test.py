"""Prepare explicit count transfers so arithmetic tactics only see scalar variables."""
from pathlib import Path
import hashlib
import json
import re

folder=Path(__file__).resolve().parent
src=(folder/'P848-theta-trans-candidate.lean').read_text(encoding='utf8')
middle=src.split('namespace Middle848\n',1)[1].split('\nend Middle848',1)[0]
pattern=r'(?m)^(?:(?:set_option [^\n]*\n)+)?(?:private )?(?:lemma|theorem|def|abbrev|structure) (\S+)'
ms=list(re.finditer(pattern,middle))
frames={m[1]:middle[m.start():ms[i+1].start() if i+1<len(ms) else len(middle)] for i,m in enumerate(ms)}
helpers='''private lemma prime_count_32k_combine_real (x c t₀ tₓ ell : ℝ)
    (hell : 0 < ell) (hL : c * (15 * ell) + t₀ ≤ tₓ)
    (hU : tₓ ≤ 2 * ell * x) (hT : 185835 * ell ≤ 4 * t₀) :
    60 * c + 185835 ≤ 8 * x := by
  apply (mul_le_mul_iff_right₀ hell).mp
  calc
    ell * (60 * c + 185835) = 4 * (c * (15 * ell)) + 185835 * ell := by ring
    _ ≤ 4 * (c * (15 * ell)) + 4 * t₀ := add_le_add_left hT _
    _ = 4 * (c * (15 * ell) + t₀) := by ring
    _ ≤ 4 * tₓ := mul_le_mul_of_nonneg_left hL (by norm_num)
    _ ≤ 4 * (2 * ell * x) := mul_le_mul_of_nonneg_left hU (by norm_num)
    _ = ell * (8 * x) := by ring

private lemma prime_count_32k_combine_nat (a s l x : ℕ)
    (hpart : l + s = a) (hs : s ≤ 3512) (hl : 60 * l + 185835 ≤ 8 * x) :
    60 * a ≤ 8 * x + 60 * 428 := by omega

private lemma prime_count_32k_combine_mod4 (a s l x : ℕ)
    (hcard : a ≤ s + l) (hs : s ≤ 1746) (hl : 60 * l + 185835 ≤ 8 * x) :
    60 * a + 60 * 1338 ≤ 8 * x := by omega

'''
gt=frames['prime_count_32k_gt']
old='    linarith\n  have hupper'
assert gt.count(old)==1
new='''    calc
      (L.card : ℝ) * (15 * Real.log 2) + (∑ p ∈ Nat.primesLE 32768, Real.log (p : ℝ))
          ≤ (∑ p ∈ L, Real.log (p : ℝ)) + (∑ p ∈ Nat.primesLE 32768, Real.log (p : ℝ)) :=
            add_le_add_right hLlog _
      _ = (∑ p ∈ Nat.primesLE 32768, Real.log (p : ℝ)) + (∑ p ∈ L, Real.log (p : ℝ)) :=
            add_comm _ _
      _ ≤ ∑ p ∈ Nat.primesLE X, Real.log (p : ℝ) := hsum_union
  have hupper'''
gt=gt.replace(old,new)
a=gt.index('    apply (mul_le_mul_iff_right₀',gt.index('  have hLbound'))
b=gt.index('  exact_mod_cast hLbound',a)
gt=gt[:a]+'''    exact prime_count_32k_combine_real (X : ℝ) (L.card : ℝ)
      (Erdos848PrimeSum.θ 32768) (Erdos848PrimeSum.θ X) (Real.log 2)
      (Real.log_pos (by norm_num : (1 : ℝ) < 2)) hLtheta hupper hth
'''+gt[b:]
pi=frames['prime_count_32k']
assert pi.rstrip().endswith('  omega')
pi=pi.rstrip()[:-len('  omega')]+'''  exact prime_count_32k_combine_nat (Nat.primesLE X).card S.card L.card X hpart hScard hL

'''
pi4=frames['prime_count_32k_mod4']
assert pi4.rstrip().endswith('  omega')
pi4=pi4.rstrip()[:-len('  omega')]+'''  exact prime_count_32k_combine_mod4
    ((Nat.primesLE X).filter (fun p => p % 4 = 1)).card
    ((Nat.primesLE 32768).filter (fun p => p % 4 = 1)).card
    ((Nat.primesLE X).filter (fun p => 32768 < p)).card X hcard hS hL

'''
for name,newbody in [('prime_count_32k_gt',helpers+gt),('prime_count_32k',pi),('prime_count_32k_mod4',pi4)]:
    assert src.count(frames[name])==1
    src=src.replace(frames[name],newbody)
candidate=folder/'P848-count-transfer-candidate.lean'
candidate.write_bytes(src.encode('utf8'))

mid=src.split('namespace Middle848\n',1)[1].split('\nend Middle848',1)[0]
ms=list(re.finditer(pattern,mid))
bank={m[1]:(m.start(),mid[m.start():ms[i+1].start() if i+1<len(ms) else len(mid)]) for i,m in enumerate(ms)}
stat='(hstats : statsPow2 15 0 = (3512, 1746, 185835))'
for name in ['theta_32768_ge','prime_count_32k_gt','prime_count_32k','prime_count_32k_mod4']:
    pos,t=bank[name]
    if name=='theta_32768_ge':
        t=t.replace('private lemma '+name+' :','private lemma '+name+' '+stat+' :')
        t=t.replace('rw [stats_p15_0] at h','rw [hstats] at h')
    else:
        extra=''
        if name=='prime_count_32k':
            extra=' (hpi : (Nat.primesLE 32768).card ≤ 3512)'
            t=t.replace('primesLE_32768_le','hpi')
        if name=='prime_count_32k_mod4':
            extra=' (hpi4 : ((Nat.primesLE 32768).filter (fun p => p % 4 = 1)).card ≤ 1746)'
            t=t.replace('primesLE_32768_mod4_le','hpi4')
        t=t.replace('private lemma '+name+' {','private lemma '+name+' '+stat+extra+' {')
        t=t.replace('theta_32768_ge\n','theta_32768_ge hstats\n')
        t=t.replace('prime_count_32k_gt hX','prime_count_32k_gt hstats hX')
    bank[name]=(pos,t)
needed={'theta_32768_ge','prime_count_32k_gt','prime_count_32k','prime_count_32k_mod4'}
todo=list(needed)
while todo:
    name=todo.pop();pos,t=bank[name]
    for dep,(p,dt) in bank.items():
        if p<pos and dep not in needed and re.search(r"(?<![\w'])"+re.escape(dep)+r"(?![\w'])",t):
            needed.add(dep);todo.append(dep)
assert not any(n.startswith('stats_p') for n in needed)
text='import P848DBase\n\nnamespace Middle848\nopen scoped BigOperators Finset Nat.Prime\nnamespace OMA.P_Erdos848_R1_H2_R1_H1\nopen Finset\n\n'
text+='\n'.join(t for n,(p,t) in bank.items() if n in needed)
text+='\nend OMA.P_Erdos848_R1_H2_R1_H1\nend Middle848\n'
out=folder/'modular/CountTransferConditional.lean'
out.write_bytes(text.encode('utf8'))
(folder/'count-transfer-scope.json').write_text(json.dumps(dict(
    candidate_sha256=hashlib.sha256(candidate.read_bytes()).hexdigest(),
    conditional_slice_sha256=hashlib.sha256(out.read_bytes()).hexdigest(),
    scope='Four count proofs conditional on already separately checked statistics and pi bounds; production candidate introduces no new premise. Actual submission untouched.'),indent=2)+'\n',encoding='utf8')
print('Prepared',len(needed),'declarations;',len(text.encode('utf8')),'bytes; actual submission untouched')

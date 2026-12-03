"""Build unmerged generic cutoff candidate and a conditional verification slice."""
from pathlib import Path
import hashlib
import json
import re

folder = Path(__file__).resolve().parent
source = folder.parents[2] / 'research-work/erdos-848-checkout/lean/Conjectures/Erdos/P848.lean'
original = source.read_bytes()
assert hashlib.sha256(original).hexdigest() == '27aff5257c427ef54088bddc248345941cac8d33a5deaefd8a598f4eadf247db'
src = original.decode('utf8')
pattern = r'(?m)^(?:(?:set_option [^\n]*\n)+)?(?:private )?(?:lemma|theorem|def|abbrev|structure) (\S+)'

def bank(text):
    mid = text.split('namespace Middle848\n', 1)[1].split('\nend Middle848', 1)[0]
    matches = list(re.finditer(pattern, mid))
    return {m[1]: (m.start(), mid[m.start():matches[i+1].start() if i+1<len(matches) else len(mid)])
            for i,m in enumerate(matches)}

frames = bank(src)
theta = bank((folder/'P848-theta-trans-candidate.lean').read_text(encoding='utf8'))['theta_32768_ge'][1]
hsum = theta[theta.index('  have hsum :'):theta.index('  rw [Erdos848PrimeSum.theta_eq_sum_primesLE_log]')]
body = theta[theta.index('  rw [Erdos848PrimeSum.theta_eq_sum_primesLE_log]'):]
body = re.sub(r'\b32768\b', 'n', body)
body = re.sub(r'\b185835\b', 'total', body)
old = '''    have ⟨_, hc, hle⟩ := Finset.mem_filter.mp hx
    exact Nat.mem_primesLE.mpr ⟨by omega, isPrimeCand32k_imp_prime hle hc⟩'''
new = '''    have ⟨hxI, hc, hle⟩ := Finset.mem_filter.mp hx
    exact Nat.mem_primesLE.mpr
      ⟨(Finset.mem_Ico.mp hxI).2.le, isPrimeCand32k_imp_prime hle hc⟩'''
assert old in body
body = body.replace(old, new)
theta_new = '''private lemma theta_lower_from_statistics (n total : ℕ)
    (hsum : ∑ x ∈ Finset.Ico 0 n, (statsStep x).2.2 = total) :
    (total : ℝ) * Real.log 2 ≤ 4 * Erdos848PrimeSum.θ n := by
''' + body + '''private lemma theta_32768_ge : (185835 : ℝ) * Real.log 2 ≤ 4 * Erdos848PrimeSum.θ 32768 := by
''' + hsum + '''  exact theta_lower_from_statistics 32768 185835 hsum

'''

gt = frames['prime_count_32k_gt'][1]
gtbody = gt[gt.index('  let L :='):]
gtbody = re.sub(r'\b32768\b', 'Y', gtbody)
gtbody = re.sub(r'\bhX\b', 'hYX', gtbody)
gtbody = gtbody.replace('have : (2 : ℕ) ^ 15 = Y := by decide', 'have : (2 : ℕ) ^ 15 = 32768 := by decide')
gtbody = gtbody.replace('have hth := theta_32768_ge', 'have hth := hTheta')
gt_new = '''private lemma prime_count_tail_from_theta (Y X : ℕ)
    (hY : 32768 ≤ Y) (hYX : Y ≤ X)
    (hTheta : (185835 : ℝ) * Real.log 2 ≤ 4 * Erdos848PrimeSum.θ Y) :
    60 * ((Nat.primesLE X).filter (fun p => Y < p)).card + 185835 ≤ 8 * X := by
''' + gtbody + '''private lemma prime_count_32k_gt {X : ℕ} (hX : 32768 ≤ X) :
    60 * ((Nat.primesLE X).filter (fun p => 32768 < p)).card + 185835 ≤ 8 * X := by
  exact prime_count_tail_from_theta 32768 X (Nat.le_refl _) hX theta_32768_ge

'''

pi = frames['prime_count_32k'][1]
pibody = pi[pi.index('  let L :='):]
pibody = re.sub(r'\b32768\b', 'Y', pibody)
pibody = pibody.replace('.trans primesLE_32768_le', '.trans hSmall')
pibody = pibody.replace(':= prime_count_32k_gt hX', ':= hTail')
pi_new = '''private lemma prime_count_from_tail (Y X : ℕ)
    (hSmall : (Nat.primesLE Y).card ≤ 3512)
    (hTail : 60 * ((Nat.primesLE X).filter (fun p => Y < p)).card + 185835 ≤ 8 * X) :
    60 * (Nat.primesLE X).card ≤ 8 * X + 60 * 428 := by
''' + pibody + '''private lemma prime_count_32k {X : ℕ} (hX : 32768 ≤ X) :
    60 * (Nat.primesLE X).card ≤ 8 * X + 60 * 428 := by
  exact prime_count_from_tail 32768 X primesLE_32768_le (prime_count_32k_gt hX)

'''

pi4 = frames['prime_count_32k_mod4'][1]
pi4body = pi4[pi4.index('  have hsub :'):]
pi4body = re.sub(r'\b32768\b', 'Y', pi4body)
pi4body = pi4body.replace('have hS := primesLE_32768_mod4_le', 'have hS := hSmall4')
pi4body = pi4body.replace('have hL := prime_count_32k_gt hX', 'have hL := hTail')
pi4_new = '''private lemma prime_count_mod4_from_tail (Y X : ℕ)
    (hSmall4 : ((Nat.primesLE Y).filter (fun p => p % 4 = 1)).card ≤ 1746)
    (hTail : 60 * ((Nat.primesLE X).filter (fun p => Y < p)).card + 185835 ≤ 8 * X) :
    60 * ((Nat.primesLE X).filter (fun p => p % 4 = 1)).card + 60 * 1338 ≤ 8 * X := by
''' + pi4body + '''private lemma prime_count_32k_mod4 {X : ℕ} (hX : 32768 ≤ X) :
    60 * ((Nat.primesLE X).filter (fun p => p % 4 = 1)).card + 60 * 1338 ≤ 8 * X := by
  exact prime_count_mod4_from_tail 32768 X primesLE_32768_mod4_le (prime_count_32k_gt hX)

'''

for name, replacement in [('theta_32768_ge', theta_new), ('prime_count_32k_gt', gt_new),
                           ('prime_count_32k', pi_new), ('prime_count_32k_mod4', pi4_new)]:
    assert src.count(frames[name][1]) == 1
    src = src.replace(frames[name][1], replacement)
candidate = folder/'P848-generic-cutoff-v1-candidate.lean'
assert not candidate.exists(), 'Do not overwrite experiment inputs'
candidate.write_bytes(src.encode('utf8'))

local = bank(src)
stats = '(hstats : statsPow2 15 0 = (3512, 1746, 185835))'
for name in ['theta_32768_ge', 'prime_count_32k_gt', 'prime_count_32k', 'prime_count_32k_mod4']:
    pos, t = local[name]
    if name == 'theta_32768_ge':
        t = t.replace('private lemma '+name+' :', 'private lemma '+name+' '+stats+' :')
        t = t.replace('rw [stats_p15_0] at h', 'rw [hstats] at h')
    else:
        extra = ''
        if name == 'prime_count_32k':
            extra = ' (hpi : (Nat.primesLE 32768).card ≤ 3512)'
            t = t.replace('primesLE_32768_le', 'hpi')
        elif name == 'prime_count_32k_mod4':
            extra = ' (hpi4 : ((Nat.primesLE 32768).filter (fun p => p % 4 = 1)).card ≤ 1746)'
            t = t.replace('primesLE_32768_mod4_le', 'hpi4')
        t = t.replace('private lemma '+name+' {', 'private lemma '+name+' '+stats+extra+' {')
        t = t.replace('hX theta_32768_ge', 'hX (theta_32768_ge hstats)')
        t = t.replace('(prime_count_32k_gt hX)', '(prime_count_32k_gt hstats hX)')
    local[name] = pos, t

needed = {'theta_32768_ge', 'prime_count_32k_gt', 'prime_count_32k', 'prime_count_32k_mod4'}
todo = list(needed)
while todo:
    name = todo.pop()
    pos, t = local[name]
    for dep, (p, dt) in local.items():
        if p < pos and dep not in needed and re.search(r"(?<![\w'])"+re.escape(dep)+r"(?![\w'])", t):
            needed.add(dep)
            todo.append(dep)
assert not any(n.startswith('stats_p') for n in needed)
text = 'import P848DBase\n\nnamespace Middle848\nopen scoped BigOperators Finset Nat.Prime\nnamespace OMA.P_Erdos848_R1_H2_R1_H1\nopen Finset\n\n'
text += '\n'.join(t for n, (p,t) in local.items() if n in needed)
text += '\nend OMA.P_Erdos848_R1_H2_R1_H1\nend Middle848\n'
out = folder/'modular/GenericCutoffV1.lean'
assert not out.exists()
out.write_bytes(text.encode('utf8'))
(folder/'generic-cutoff-v1-scope.json').write_text(json.dumps({
    'canonical_source_sha256': hashlib.sha256(original).hexdigest(),
    'candidate_sha256': hashlib.sha256(candidate.read_bytes()).hexdigest(),
    'conditional_slice_sha256': hashlib.sha256(out.read_bytes()).hexdigest(),
    'scope': 'Generic helpers plus four wrappers, conditional only on independently checked exact stats and pi bounds. No new premise in production candidate. Uncompiled draft.',
    'actual_source_changed': False,
}, indent=2)+'\n', encoding='utf8')
print(json.dumps({'declarations':len(needed), 'bytes':len(out.read_bytes()),
                  'candidate_sha256':hashlib.sha256(candidate.read_bytes()).hexdigest()}))

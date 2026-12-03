"""Stage a kernel-checked branch decomposition of all 21 closed QR certificates."""
from pathlib import Path
import hashlib
import json
import re
import runpy

folder=Path(__file__).resolve().parent
workspace=folder.parents[2]
checkout=workspace/'research-work/erdos-848-checkout'
source=checkout/'lean/Conjectures/Erdos/P848.lean'
old=source.read_bytes()
assert hashlib.sha256(old).hexdigest()=='0e6d78ced20c953addd04c26994bf33d471fa0a169715c178c43136855946b93'
test=(folder/'QRBranchSplitUnlimited.lean').read_text(encoding='utf8')
validation=json.loads((folder/'sequential-slices/qr-three-level-unlimited.json').read_text())
assert validation['exit']==0 and validation['source_sha256']==hashlib.sha256((folder/'QRBranchSplitUnlimited.lean').read_bytes()).hexdigest()
helper=test.split('private lemma checkQRTree_cons_true',1)[1].split('set_option maxHeartbeats 0 in',1)[0]
helper='private lemma checkQRTree_cons_true'+helper
proof='''by
  apply checkQRTree_cons_true <;>
    (try intro h) <;>
    apply checkQRTree_cons_true <;>
    (try intro h) <;>
    apply checkQRTree_cons_true <;>
    (try intro h) <;>
    decide +kernel'''

def repair(text):
    marker='private lemma qrTree_sound'
    assert text.count(marker)==1
    text=text.replace(marker,helper+'\n'+marker)
    pattern=re.compile(r'(?m)^private lemma (cert_\w+) :([\s\S]*?)(?=\n\n(?:\n|private |set_option |open ))')
    count=0
    def replace(m):
        nonlocal count
        block=m[0]
        assert block.count('by decide +kernel')==1,m[1]
        count+=1
        return 'set_option maxHeartbeats 0 in\n'+block.replace('by decide +kernel',proof)
    text=pattern.sub(replace,text)
    assert count==21,count
    return text

fixed=repair(old.decode('utf8'))
guard=runpy.run_path(str(checkout/'tools/goldbach.py'))
guard['local_check_proof'](fixed.encode('utf8'),{'imports':[]},checkout)
staged=folder/'P848-branch-repair.lean'
staged.write_bytes(fixed.encode('utf8'))
slice_text=(folder/'middle-slices/P848MiddleCasesRepaired.lean').read_text(encoding='utf8')
slice_fixed=repair(slice_text)
(folder/'middle-slices/P848MiddleCasesBranchSplit.lean').write_text(slice_fixed,encoding='utf8')
record=dict(previous_sha256=hashlib.sha256(old).hexdigest(),staged_sha256=hashlib.sha256(staged.read_bytes()).hexdigest(),staged_bytes=staged.stat().st_size,changed_certificates=21,static_guard='passed',worst_certificate_validation='sequential-slices/qr-three-level-unlimited.json',whole_file_compilation='not yet passed',independent_replay='not yet passed')
(folder/'branch-repair.json').write_text(json.dumps(record,indent=2)+'\n',encoding='utf8')
print(json.dumps(record))

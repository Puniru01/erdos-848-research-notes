"""Prepare and statically check a combined candidate, then optionally merge tested patches."""
from pathlib import Path
import argparse
import hashlib
import importlib.util
import json

parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('--merge',action='store_true')
args=parser.parse_args()
folder=Path(__file__).resolve().parent
workspace=folder.parents[2]
repo=workspace/'research-work/erdos-848-checkout'
source=repo/'lean/Conjectures/Erdos/P848.lean'
original=source.read_bytes()
assert hashlib.sha256(original).hexdigest()=='27aff5257c427ef54088bddc248345941cac8d33a5deaefd8a598f4eadf247db'
generic=(folder/'P848-generic-cutoff-v1-candidate.lean').read_bytes()
assert hashlib.sha256(generic).hexdigest()=='c2029267c1698f72179e193e6f89999d16986c3dbde851534e86b54a69efaec6'
text=generic.decode('utf8')
diag=(folder/'DiagWeightChunkV4.lean').read_text(encoding='utf8')
patch=diag[diag.index('private def diagWeightRange'):diag.index('\nend DiagWeightDiagnostic')]
start=text.index('private lemma diag_weight_120_le :')
end=text.index('private lemma card_Icc_mod_ge',start)
old=text[start:end]
assert 'decide +kernel' in old and old.count('private lemma')==1
text=text[:start]+patch+'\n\n'+text[end:]
data=text.encode('utf8')
candidate=folder/'P848-generic-diag-v1-candidate.lean'
if candidate.exists():assert candidate.read_bytes()==data
else:candidate.write_bytes(data)

spec=importlib.util.spec_from_file_location('goldbach_cli',repo/'tools/goldbach.py')
cli=importlib.util.module_from_spec(spec)
spec.loader.exec_module(cli)
lease=json.loads((repo/'.git/goldbach-lease.json').read_text(encoding='utf8'))
cli.local_check_proof(data,lease['gap'],repo)
formal=json.loads((folder.parent/'formal-submission.json').read_text(encoding='utf8'))
assert formal['frozen_statement'] in text
assert len(data)<=2*1024*1024
record=dict(source_sha256=hashlib.sha256(data).hexdigest(),source_bytes=len(data),
    previous_source_sha256=hashlib.sha256(original).hexdigest(),
    frozen_statement_sha256=hashlib.sha256(formal['frozen_statement'].encode()).hexdigest(),
    official_static_guard='passed',whole_file_compilation_passed=False,independent_replay_passed=False,
    changes=['four generic cutoff helpers with original producer signatures preserved',
             'sixteen 900-term diagonal certificates and generic range assembly'],
    submitted=False)
if args.merge:
    for label,checked_source in [('generic-cutoff-v1',folder/'modular/GenericCutoffV1.lean'),
                                  ('diag-weight-chunk-v4',folder/'DiagWeightChunkV4.lean')]:
        check=json.loads((folder/'sequential-slices'/f'{label}.json').read_text(encoding='utf8'))
        assert check['exit']==0
        assert check['source_sha256']==hashlib.sha256(checked_source.read_bytes()).hexdigest()
    history=folder/'history/before-generic-and-diag'
    history.mkdir(parents=True,exist_ok=True)
    backup=history/'P848.lean'
    if backup.exists():assert backup.read_bytes()==original
    else:backup.write_bytes(original)
    source.write_bytes(data)
    record['merged']=True
else:record['merged']=False
(folder/'generic-diag-v1-candidate.json').write_text(json.dumps(record,indent=2)+'\n',encoding='utf8')
print(json.dumps(record))

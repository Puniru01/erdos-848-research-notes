"""Preserve the exact work and accurately record the user's stop instruction."""
from pathlib import Path
from datetime import datetime, timezone, timedelta
import hashlib
import json
import shutil
import subprocess

folder=Path(__file__).resolve().parent
workspace=folder.parents[2]
source=workspace/'research-work/erdos-848-checkout/lean/Conjectures/Erdos/P848.lean'
data=source.read_bytes()
digest=hashlib.sha256(data).hexdigest()
assert digest=='91b04a4f4011d59a801a6122bcac66e3f2a393e2cb4295d3de3e8d998de7f3c1'
stamp=datetime.now(timezone(timedelta(hours=8))).isoformat(timespec='seconds')
path=folder/'full-incremental'/digest/'progress.json'
journal=json.loads(path.read_text(encoding='utf8'))
assert len(journal['completed'])==15
assert not journal.get('active')
attempt=journal['unresolved']
assert attempt['index']==15 and attempt['exit']==4294967295
attempt.update(operator_cancelled=True,user_requested_stop=True,
               reason='User requested stopping because another participant had moved ahead; not a Lean proof error.')
journal.update(stopped_at=stamp,stopped_by_user=True,full_file_incremental_compile_passed=False,
               stop_reason='User requested no further runs or submission.')
path.write_text(json.dumps(journal,indent=2)+'\n',encoding='utf8')

snapshot=folder/'stopped-20261203'
snapshot.mkdir(exist_ok=True)
saved=snapshot/'P848.lean'
if saved.exists():assert saved.read_bytes()==data
else:saved.write_bytes(data)
submitrepo=workspace/'research-work/erdos-848-submit-20261203'
gitdir=Path(subprocess.check_output(['git','-C',str(submitrepo),'rev-parse','--absolute-git-dir']).decode('utf8').strip())
assert not (gitdir/'goldbach-lease.json').exists()
record=dict(stopped_at=stamp,status='stopped_at_user_request',source_sha256=digest,
    source_bytes=len(data),preserved_source=str(saved),
    complete_actual_prefixes_passed=15,total_prefixes=16,
    all_actual_middle_producers_and_engine_assembly_passed=True,
    all_21_qr_certificates_joined_in_actual_prefix=True,
    whole_file_compilation_passed=False,independent_kernel_replay_passed=False,
    final_compile_attempt='Cancelled at user request; no success claimed',
    new_submission_made=False,new_task_claimed=False,
    previous_submission_id='77447330d6f356296fd9a9e8ff760c2bf52ced2a',
    previous_submission_state='rejected',
    journal=str(path),checkpoint_preserved=str(path.parent/'current.snap'),
    note='The user competition rationale was not independently checked; no additional network action was taken.')
(snapshot/'status.json').write_text(json.dumps(record,indent=2)+'\n',encoding='utf8')
p=folder/'progress.json'
progress=json.loads(p.read_text(encoding='utf8'))
progress.update(updated_at=stamp,current_work='stopped at user request',stopped_by_user=True,
    whole_file_compilation_passed=False,whole_file_independent_replay_passed=False,
    new_submission_made=False,exact_source_incremental_prefixes_passed=15,
    qr_certificates_joined_in_actual_prefix=21,stop_record=str(snapshot/'status.json'))
p.write_text(json.dumps(progress,indent=2)+'\n',encoding='utf8')
candidate=folder/'generic-diag-v1-candidate.json'
c=json.loads(candidate.read_text(encoding='utf8'))
c.update(status='stopped_at_user_request',whole_file_compilation_passed=False,
         independent_replay_passed=False,submitted=False,stop_record=str(snapshot/'status.json'))
candidate.write_text(json.dumps(c,indent=2)+'\n',encoding='utf8')
print(json.dumps(record))

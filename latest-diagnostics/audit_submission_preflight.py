"""Read-only preflight against current official checkout and installed pinned packages."""
from pathlib import Path
from datetime import datetime, timezone, timedelta
import hashlib
import importlib.util
import json
import subprocess

folder=Path(__file__).resolve().parent
workspace=folder.parents[2]
repo=workspace/'research-work/erdos-848-submit-20261203'
oldrepo=workspace/'research-work/erdos-848-checkout'
source=oldrepo/'lean/Conjectures/Erdos/P848.lean'
data=source.read_bytes()
digest=hashlib.sha256(data).hexdigest()
registry=json.loads((repo/'research/problems.json').read_text(encoding='utf8'))
gap=next(g for g in registry['erdos']['gaps'] if g['id']=='L-erdos-p848')
assert gap['file']=='lean/Conjectures/Erdos/P848.lean'
assert gap['module']=='Conjectures.Erdos.P848'
assert source.name=='P848.lean'
assert gap['statement'] in data.decode('utf8')
spec=importlib.util.spec_from_file_location('latest_goldbach_cli',repo/'tools/goldbach.py')
cli=importlib.util.module_from_spec(spec)
spec.loader.exec_module(cli)
cli.local_check_proof(data,gap,repo)

def git(path,*args):
    return subprocess.check_output(['git','-C',str(path),*args]).decode('utf8').strip()

manifest=json.loads((repo/'lean/lake-manifest.json').read_text(encoding='utf8'))
oldmanifest=json.loads((oldrepo/'lean/lake-manifest.json').read_text(encoding='utf8'))
pins={p['name']:p['rev'] for p in manifest['packages']}
assert pins=={p['name']:p['rev'] for p in oldmanifest['packages']}
packages=workspace/'goldbach-work/lean/.lake/packages'
checked=[]
for name,rev in pins.items():
    installed=packages/name
    actual=git(installed,'rev-parse','HEAD')
    dirty=git(installed,'status','--porcelain','--untracked-files=no')
    assert actual==rev,(name,actual,rev)
    assert not dirty,(name,'Tracked package edits present')
    checked.append(dict(name=name,revision=actual,tracked_tree_clean=True))
binary=Path.home()/'.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean.exe'
version=subprocess.check_output([str(binary),'--version']).decode('utf8').strip()
assert '4.36.0' in version
assert (repo/'lean/lean-toolchain').read_bytes()==(oldrepo/'lean/lean-toolchain').read_bytes()
result=dict(checked_at=datetime.now(timezone(timedelta(hours=8))).isoformat(timespec='seconds'),
    source_sha256=digest,source_bytes=len(data),official_base=git(repo,'rev-parse','HEAD'),
    official_static_guard='passed',frozen_statement_sha256=hashlib.sha256(gap['statement'].encode()).hexdigest(),
    assigned_file=gap['file'],assigned_module=gap['module'],compiler=version,packages=checked,
    scope='Static/filename/frozen statement/dependency checks only; no full compile or replay claim')
out=folder/'preflight'
out.mkdir(exist_ok=True)
record=out/f'{digest}.json'
assert not record.exists(),'Preserve prior preflight; use a new source version or inspect existing record'
record.write_text(json.dumps(result,indent=2)+'\n',encoding='utf8')
print(json.dumps(result))

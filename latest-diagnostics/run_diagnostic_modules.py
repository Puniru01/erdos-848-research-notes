"""Run diagnostic modules one at a time, stopping at the first unresolved module."""
from pathlib import Path
import argparse
import hashlib
import json
import subprocess
import sys

p=argparse.ArgumentParser(description=__doc__)
p.add_argument('--group',choices=['small','middle','high','all'],default='small')
p.add_argument('--seconds',type=int,default=600)
args=p.parse_args()
folder=Path(__file__).resolve().parent
manifest=json.loads((folder/'modular/manifest.json').read_text())
results=[]
for item in manifest['modules']:
    if (folder/'pause-modules.flag').exists():
        print('Paused between modules; all completed records preserved',flush=True)
        break
    part=item['part']
    selected=part=='Base' or args.group=='all' or (args.group=='high' and part.startswith('High')) or part.lower().startswith(args.group)
    if not selected: continue
    source=folder/'modular'/f'{item["module"]}.lean'
    label=item['module']+'-'+item['sha256'][:12]
    record=folder/'sequential-slices'/f'{label}.json'
    artifact=source.with_suffix('.olean')
    if record.exists():
        previous=json.loads(record.read_text())
        if previous.get('exit')==0 and artifact.exists() and previous.get('olean_sha256')==hashlib.sha256(artifact.read_bytes()).hexdigest():
            print('CACHED',part,flush=True)
            results.append(previous)
            continue
        print('UNRESOLVED prior run',label,flush=True)
        break
    command=[sys.executable,'-B',str(folder/'run_recorded_slice.py'),str(source),'--label',label,'--sync','--seconds',str(args.seconds)]
    result=subprocess.run(command)
    if result.returncode or not record.exists(): break
    entry=json.loads(record.read_text())
    results.append(entry)
    if entry.get('exit')!=0:
        print('UNRESOLVED',part,entry.get('exit'),flush=True)
        break
(folder/'sequential-slices'/f'modular-{args.group}-summary.json').write_text(json.dumps(results,indent=2)+'\n',encoding='utf8')

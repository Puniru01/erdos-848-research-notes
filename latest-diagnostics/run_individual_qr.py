"""Compile only QR certificates that do not already have a local Lean pass."""
from pathlib import Path
import json
import subprocess
import sys

folder=Path(__file__).resolve().parent
manifest=json.loads((folder/'qr-individual/manifest.json').read_text())
rows=[]
for item in manifest['certificates']:
    if 'existing_validation' in item:
        rows.append(item)
        continue
    label='individual-'+item['name']+'-'+item['sha256'][:12]
    record=folder/item['validation_record'] if 'validation_record' in item else folder/'sequential-slices'/f'{label}.json'
    if not record.exists():
        command=[sys.executable,'-B',str(folder/'run_recorded_slice.py'),str(folder/'qr-individual'/item['file']),'--label',label,'--sync','--seconds','300']
        result=subprocess.run(command)
        if result.returncode or not record.exists():break
    d=json.loads(record.read_text())
    rows.append(dict(name=item['name'],validation=str(record),exit=d.get('exit')))
    if d.get('exit')!=0:break
(folder/'qr-individual/results.json').write_text(json.dumps(rows,indent=2)+'\n',encoding='utf8')
print('QR progress:',len(rows),'of',len(manifest['certificates']),flush=True)

"""Compile exact submitted module in serial incremental prefixes, then its entire file.

No imports, declarations, premises, or proof bodies are altered. The final input
is byte-identical to the canonical source. Prefix passes alone are not a full pass.
"""
import argparse
from datetime import datetime, timezone, timedelta
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import time

parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('--seconds',type=int,default=1800,help='Per-prefix time limit')
parser.add_argument('--stages',type=int,default=0)
parser.add_argument('--reuse',type=Path,help='Prior progress.json; exact unchanged prefix and same source path required')
args=parser.parse_args()
folder=Path(__file__).resolve().parent
workspace=folder.parents[2]
source=workspace/'research-work/erdos-848-checkout/lean/Conjectures/Erdos/P848.lean'
data=source.read_bytes()
text=data.decode('utf8')
digest=hashlib.sha256(data).hexdigest()
out=folder/'full-incremental'/digest
project=folder/'full-incremental/source'
scratch=project/'Conjectures/Erdos/P848.lean'
artifact=out/'lib/Conjectures/Erdos/P848.olean'
scratch.parent.mkdir(parents=True,exist_ok=True)
artifact.parent.mkdir(parents=True,exist_ok=True)
binary=Path.home()/'.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean.exe'
packages=workspace/'goldbach-work/lean/.lake/packages'
revision=subprocess.check_output(['git','-C',str(packages/'mathlib'),'rev-parse','HEAD'],text=True).strip()
assert revision=='fc4f59e577feb1a4956671bc04ac18aaaf8cd842'
env=dict(os.environ)
env['LEAN_PATH']=os.pathsep.join(map(str,sorted(packages.glob('*/.lake/build/lib/lean'))))
env['PATH']=str(binary.parent)+os.pathsep+env['PATH']

boundaries=[]
def before(marker,label):
    assert text.count(marker)==1,(label,text.count(marker))
    position=text.index(marker)
    while position:
        previous=text.rfind('\n',0,position-1)+1
        line=text[previous:position].strip()
        if line.startswith('set_option ') and line.endswith(' in'):
            position=previous
        else:break
    boundaries.append((position,label))
before('namespace High1848\n','base')
before('namespace High3848\n','high1-high2')
before('namespace High4848\n','high3')
before('namespace Middle848\n','high4')
before('private lemma theta_lower_from_statistics','middle-nat')
before('private lemma exists_prime_sq_dvd','middle-generic-counts')
before('private lemma cert_ib_cop_10M','middle-residues')
certs=list(re.finditer(r'(?m)^(?:(?:set_option [^\n]*\n)+)?private lemma cert_\S+',text))
assert len(certs)==21
for i in (4,8,12,16,20):
    boundaries.append((certs[i].start(),f'middle-certificates-through-{i}'))
before('private def diagBadPrimes120','middle-certificates-through-21')
before('structure VerifiedEngine','middle-producers')
before('namespace Small848\n','middle-assembled')
boundaries.append((len(text),'entire-file'))
boundaries.sort()
assert all(a[0]<b[0] for a,b in zip(boundaries,boundaries[1:]))
journalpath=out/'progress.json'
if journalpath.exists():
    journal=json.loads(journalpath.read_text())
    assert journal['source_sha256']==digest
    assert not journal.get('unresolved'),'Inspect failed attempt before resuming'
else:
    journal=dict(scope=__doc__,source_sha256=digest,source_bytes=len(data),mathlib=revision,
                 module='Conjectures.Erdos.P848',boundaries=boundaries,completed=[])
    (out/'canonical.snapshot.lean').write_bytes(data)
cache=out/'current.snap'
nextcache=out/'next.snap'
def save():journalpath.write_text(json.dumps(journal,indent=2)+'\n',encoding='utf8')
if args.reuse and not journal['completed']:
    priorpath=args.reuse.resolve()
    prior=json.loads(priorpath.read_text())
    entries=prior['completed']
    assert entries and prior['mathlib']==revision
    olddata=(priorpath.parent/'canonical.snapshot.lean').read_bytes()
    assert hashlib.sha256(olddata).hexdigest()==prior['source_sha256']
    n=entries[-1]['prefix_bytes']
    assert olddata[:n]==data[:n], 'Cannot reuse a changed prefix'
    assert entries[-1]['prefix_sha256']==hashlib.sha256(data[:n]).hexdigest()
    assert prior['boundaries'][:len(entries)]==[list(x) for x in boundaries[:len(entries)]]
    assert entries[-1]['argv'][-1]==str(scratch), 'Keep source path fixed for snapshot reuse'
    shutil.copy2(priorpath.parent/'current.snap',cache)
    shutil.copy2(priorpath.parent/'current.snap.deps',cache.with_suffix('.snap.deps'))
    journal['completed']=[dict(x,reused_from=str(priorpath)) for x in entries]
    journal['reused_unchanged_prefix_sha256']=hashlib.sha256(data[:n]).hexdigest()
    save()
for i,(end,label) in enumerate(boundaries):
    if i<len(journal['completed']):continue
    if args.stages and i>=args.stages:break
    assert hashlib.sha256(source.read_bytes()).hexdigest()==digest,'Canonical source changed'
    prefix=text[:end].encode('utf8')
    scratch.write_bytes(prefix)
    is_final = i == len(boundaries)-1
    command=[str(binary),'--threads=1','--tstack=65536','--json','-DElab.async=false','-DmaxErrors=10',
             '--root='+str(project)]
    if is_final:
        # The previous calls implied false through --incr-save. Keep the same
        # effective option on load, without serializing another unused snapshot.
        command+=['-Dinternal.cmdlineSnapshots=false']
    else:
        command+=['--incr-save='+str(nextcache)]
    if journal['completed']:
        assert cache.exists() and cache.with_suffix('.snap.deps').exists()
        command+=['--incr-load='+str(cache)]
    command+=['-o',str(artifact),str(scratch)]
    log=out/(f'{i:02}-{label}-no-final-snapshot.log' if is_final else f'{i:02}-{label}.log')
    item=dict(index=i,label=label,prefix_bytes=len(prefix),prefix_sha256=hashlib.sha256(prefix).hexdigest(),
              argv=command,log=str(log),started_at=datetime.now(timezone(timedelta(hours=8))).isoformat(timespec='seconds'))
    start=time.monotonic()
    with log.open('wb') as output:
        process=subprocess.Popen(command,cwd=project,env=env,stdout=output,stderr=subprocess.STDOUT)
        item['pid']=process.pid
        journal['active']=item
        save()
        print('START',i,label,'pid',process.pid,flush=True)
        try:code=process.wait(timeout=args.seconds)
        except subprocess.TimeoutExpired:
            process.kill();process.wait();code='timeout'
    item.update(exit=code,elapsed_seconds=round(time.monotonic()-start,2),log_bytes=log.stat().st_size)
    if code!=0:
        journal['unresolved']=item
        journal.pop('active',None)
        save()
        print('UNRESOLVED',i,label,code,flush=True)
        break
    if not is_final:
        assert nextcache.exists() and nextcache.with_suffix('.snap.deps').exists()
        nextcache.replace(cache)
        nextcache.with_suffix('.snap.deps').replace(cache.with_suffix('.snap.deps'))
        item['snapshot_bytes']=cache.stat().st_size
    else:
        item['final_snapshot_saved']=False
    journal['completed'].append(item)
    journal.pop('active',None)
    save()
    print('PASS',i,label,item['elapsed_seconds'],flush=True)
if len(journal['completed'])==len(boundaries):
    assert scratch.read_bytes()==data
    assert hashlib.sha256(source.read_bytes()).hexdigest()==digest
    journal.update(full_file_incremental_compile_passed=True,olean_sha256=hashlib.sha256(artifact.read_bytes()).hexdigest())
    save()
    fullout=folder/'full-build'
    destination=fullout/'Conjectures/Erdos/P848.olean'
    destination.parent.mkdir(parents=True,exist_ok=True)
    record=fullout/f'{digest}.compile.json'
    assert not record.exists(),'Preserve earlier full compile records'
    shutil.copy2(artifact,destination)
    result=dict(mode='compile',method='exact-source incremental prefixes followed by entire file',exit=0,
                source_sha256=digest,source_bytes=len(data),mathlib=revision,
                olean_sha256=journal['olean_sha256'],incremental_journal=str(journalpath),
                elapsed_seconds=sum(x['elapsed_seconds'] for x in journal['completed']))
    record.write_text(json.dumps(result,indent=2)+'\n',encoding='utf8')
    print('FULL_FILE_COMPILE_PASS',digest,flush=True)
print('Completed',len(journal['completed']),'/',len(boundaries),flush=True)

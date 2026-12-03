"""Check the unchanged middle proof via Lean's incremental snapshots.

This is a diagnostic module importing the previously checked base module. It is
not the monolithic submitted module and cannot establish a full-submission pass.
No theorem is assumed and no proof is removed from the middle code.
"""
import argparse
from datetime import datetime, timezone, timedelta
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import time

parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('--stages',type=int,default=0,help='Stop after this many total checkpoints; 0 means all')
parser.add_argument('--seconds',type=int,default=300)
parser.add_argument('--jump-to',type=int,default=-1,help='Check a larger prefix at once, covering intervening checkpoint boundaries')
parser.add_argument('--batch',type=int,default=1,help='Number of logical checkpoint boundaries covered by each compiler invocation')
args=parser.parse_args()
root=Path(__file__).resolve().parent
workspace=root.parents[2]
source=workspace/'research-work/erdos-848-checkout/lean/Conjectures/Erdos/P848.lean'
data=source.read_bytes()
digest=hashlib.sha256(data).hexdigest()
text=data.decode('utf8')
body=text[text.index('namespace Middle848\n'):text.index('namespace Small848\n')]
matches=list(re.finditer(r'(?m)^(?:(?:set_option [^\n]*\n)+)?(?:private )?(?:lemma|theorem|def|abbrev|structure) (\S+)',body))
starts=[0]
for i,m in enumerate(matches):
    after=matches[i+1].start() if i+1<len(matches) else len(body)
    if 'decide +kernel' in body[m.start():after]:
        if m.start()>starts[-1]:starts.append(m.start())
        if after<len(body):starts.append(after)
    elif m.start()>starts[-1] and body[starts[-1]:m.start()].count('\n')>=350:
        starts.append(m.start())
if starts[-1]!=len(body):starts.append(len(body))
ends=starts[1:]
out=root/'incremental-middle'/digest[:16]
out.mkdir(parents=True,exist_ok=True)
lean=Path.home()/'.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean.exe'
packages=workspace/'goldbach-work/lean/.lake/packages'
env=dict(os.environ)
env['LEAN_PATH']=os.pathsep.join(map(str,[root/'modular',out,*sorted(packages.glob('*/.lake/build/lib/lean'))]))
env['PATH']=str(lean.parent)+os.pathsep+env['PATH']
scratch=out/'P848MiddleIncremental.lean'
artifact=scratch.with_suffix('.olean')
cache=out/'current.snap'
nextcache=out/'next.snap'
cachedeps=out/'current.snap.deps'
nextdeps=out/'next.snap.deps'
record=out/'progress.json'
if record.exists():
    journal=json.loads(record.read_text())
    assert journal['source_sha256']==digest
    assert not journal.get('unresolved'), 'Preserve failed run; inspect before retrying'
else:
    journal=dict(scope=__doc__,source_sha256=digest,source_bytes=len(data),
                 total_checkpoints=len(ends),completed=[],
                 actual_line_offset=text[:text.index('namespace Middle848\n')].count('\n')-2)
if cache.exists() and not cachedeps.exists() and nextdeps.exists():
    # Recover the sidecar produced by the first probe before sidecar rotation was added.
    nextdeps.replace(cachedeps)
def save():record.write_text(json.dumps(journal,indent=2)+'\n',encoding='utf8')
for i,end in enumerate(ends):
    if i<len(journal['completed']):continue
    if args.stages and i>=args.stages:break
    if args.jump_to>=0 and i<args.jump_to:continue
    target=min(len(journal['completed'])+max(1,args.batch)-1,len(ends)-1,
               args.stages-1 if args.stages else len(ends)-1)
    if args.jump_to<0 and i!=target:continue
    prefix=('import P848DBase\n\n'+body[:end]).encode('utf8')
    scratch.write_bytes(prefix)
    command=[str(lean),'--threads=1','--tstack=65536','--json','-DElab.async=false','-DmaxErrors=10',
             '--incr-save='+str(nextcache)]
    if journal['completed']:
        assert cache.exists() and cachedeps.exists()
        command+=['--incr-load='+str(cache)]
    command+=['-o',str(artifact),str(scratch)]
    log=out/f'checkpoint-{i:03}.log'
    item=dict(index=i,prefix_bytes=len(prefix),prefix_sha256=hashlib.sha256(prefix).hexdigest(),
              prefix_lines=prefix.count(b'\n'),argv=command,
              started_at=datetime.now(timezone(timedelta(hours=8))).isoformat(timespec='seconds'))
    journal['active']=item
    started=time.monotonic()
    with log.open('wb') as output:
        process=subprocess.Popen(command,cwd=out,env=env,stdout=output,stderr=subprocess.STDOUT)
        item['pid']=process.pid
        save()
        print('START checkpoint',i,'/',len(ends),'lines',item['prefix_lines'],'pid',process.pid,flush=True)
        try:code=process.wait(timeout=args.seconds)
        except subprocess.TimeoutExpired:
            process.kill();process.wait();code='timeout'
    item.update(exit=code,elapsed_seconds=round(time.monotonic()-started,2),log_bytes=log.stat().st_size)
    if code!=0:
        journal['unresolved']=item
        save()
        print('UNRESOLVED',i,code,flush=True)
        break
    assert nextcache.is_file()
    assert nextdeps.is_file()
    assert out.resolve().is_relative_to(workspace.resolve())
    nextcache.replace(cache)
    nextdeps.replace(cachedeps)
    item['snapshot_bytes']=cache.stat().st_size
    while len(journal['completed'])<i:
        journal['completed'].append(dict(index=len(journal['completed']),covered_by_checkpoint=i,
                                        scope='Checked within the larger successful prefix; not separately timed'))
    journal['completed'].append(item)
    journal.pop('active',None)
    save()
    print('PASS checkpoint',i,item['elapsed_seconds'],'seconds; snapshot',item['snapshot_bytes'],'bytes',flush=True)
if len(journal['completed'])==len(ends):
    journal['middle_incremental_compilation_passed']=True
    journal['olean_sha256']=hashlib.sha256(artifact.read_bytes()).hexdigest()
    save()
print('Completed',len(journal['completed']),'/',len(ends),'checkpoints',flush=True)

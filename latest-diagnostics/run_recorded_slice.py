"""Compile a diagnostic slice in the pinned toolchain and preserve its exact log."""
import argparse
from datetime import datetime, timezone, timedelta
import hashlib
import json
import os
from pathlib import Path
import subprocess
import time

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('source', type=Path)
parser.add_argument('--label', required=True)
parser.add_argument('--seconds', type=int, default=1200)
parser.add_argument('--sync', action='store_true')
parser.add_argument('--threads', type=int, default=1)
parser.add_argument('--max-errors', type=int, default=10)
args = parser.parse_args()
folder = Path(__file__).resolve().parent
workspace = folder.parents[2]
source = args.source.resolve()
binary = Path.home()/'.elan/toolchains/leanprover--lean4---v4.36.0/bin/lean.exe'
packages = workspace/'goldbach-work/lean/.lake/packages'
out = folder/'sequential-slices'
out.mkdir(exist_ok=True)
env = dict(os.environ)
env['LEAN_PATH'] = os.pathsep.join(map(str, [source.parent, out, *sorted(packages.glob('*/.lake/build/lib/lean'))]))
env['PATH'] = str(binary.parent)+os.pathsep+env['PATH']
command = [str(binary), f'--threads={args.threads}', '--tstack=65536', '--json', f'-DmaxErrors={args.max_errors}']
if args.sync:
    command += ['-DElab.async=false']
artifact = source.with_suffix('.olean')
command += ['-o', str(artifact), str(source)]
record = out/f'{args.label}.json'
log = out/f'{args.label}.log'
assert not record.exists(), 'Preserve prior runs; choose a new label'
digest = hashlib.sha256(source.read_bytes()).hexdigest()
result = dict(source=str(source), source_sha256=digest, source_bytes=source.stat().st_size,
              argv=command, started_at=datetime.now(timezone(timedelta(hours=8))).isoformat(timespec='seconds'),
              timeout_seconds=args.seconds, scope='diagnostic slice; not a full submitted-file pass')
def save():
    record.write_text(json.dumps(result, indent=2)+'\n', encoding='utf8')
start = time.monotonic()
with log.open('wb') as output:
    process = subprocess.Popen(command, cwd=source.parent, env=env, stdout=output, stderr=subprocess.STDOUT)
    result['pid'] = process.pid
    save()
    print('START', args.label, process.pid, flush=True)
    try:
        code = process.wait(timeout=args.seconds)
    except subprocess.TimeoutExpired:
        process.kill()
        process.wait()
        code = 'timeout'
result.update(exit=code, elapsed_seconds=round(time.monotonic()-start, 2), log_bytes=log.stat().st_size)
assert hashlib.sha256(source.read_bytes()).hexdigest()==digest
if code==0 and artifact.exists():
    result['olean_sha256']=hashlib.sha256(artifact.read_bytes()).hexdigest()
save()
print(json.dumps({key:result[key] for key in ('source_sha256','exit','elapsed_seconds','log_bytes')},ensure_ascii=False), flush=True)

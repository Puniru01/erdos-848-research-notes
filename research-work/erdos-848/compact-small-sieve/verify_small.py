"""Replay the small-prime table in the pinned Windows environment."""
from datetime import datetime, timezone
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import time

here = Path(__file__).resolve().parent
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--replay-only', action='store_true')
args = parser.parse_args()
pkgs = here.parents[2]/'goldbach-work/lean/.lake/packages'
bin_dir = Path.home()/'.elan/toolchains/leanprover--lean4---v4.36.0/bin'
source = here/'SmallSieve848.lean'
env = dict(os.environ)
env['PATH'] = str(bin_dir) + os.pathsep + env['PATH']
env['LEAN_PATH'] = os.pathsep.join(map(str, [here, *(p for p in pkgs.glob('*/.lake/build/lib/lean') if p.is_dir())]))
revision = subprocess.check_output(['git', '-C', pkgs/'mathlib', 'rev-parse', 'HEAD'], text=True).strip()
assert revision == 'fc4f59e577feb1a4956671bc04ac18aaaf8cd842'
result = {'mathlib': revision, 'source_sha256': hashlib.sha256(source.read_bytes()).hexdigest(),
          'started_utc': datetime.now(timezone.utc).isoformat()}
cmd = [bin_dir/'lean.exe', '-j1', '-o', 'SmallSieve848.olean', source.name]
step = 'compile'
if args.replay_only:
    previous = json.loads((here/'compile.json').read_text(encoding='utf-8'))
    assert previous['exit'] == 0 and previous['source_sha256'] == result['source_sha256']
    result['olean_sha256'] = hashlib.sha256((here/'SmallSieve848.olean').read_bytes()).hexdigest()
    cmd = [bin_dir/'leanchecker.exe', '-v', source.stem]
    step = 'replay'
t = time.monotonic()
with (here/(step+'.log')).open('wb') as log:
    result['exit'] = subprocess.run(cmd, cwd=here, env=env, stdout=log, stderr=subprocess.STDOUT).returncode
result['seconds'] = round(time.monotonic()-t, 2)
(here/(step+'.json')).write_text(json.dumps(result, indent=2)+'\n', encoding='utf-8')
print(result, flush=True)
raise SystemExit(result['exit'])

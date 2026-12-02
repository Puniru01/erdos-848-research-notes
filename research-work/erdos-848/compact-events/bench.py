"""Use the same process counters and pinned toolchain as compact-mask/check.py."""
import argparse
import ctypes
from ctypes import wintypes
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import time

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here.parent/'compact-prefix'))
from bench_checkpoint import MemoryCounters

parser = argparse.ArgumentParser()
parser.add_argument('module')
parser.add_argument('--replay', action='store_true')
args = parser.parse_args()
assert args.module.isidentifier()
source = here/(args.module+'.lean')
bin_dir = Path.home()/'.elan/toolchains/leanprover--lean4---v4.36.0/bin'
stats = {'module': args.module, 'lean':'4.36.0', 'source_sha256':hashlib.sha256(source.read_bytes()).hexdigest()}
env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [here, here.parent/'compact-mask'])))
jobs = [('compile', [bin_dir/'lean.exe', '-j1', '-o', source.with_suffix('.olean'), source.name])]
if args.replay:
    jobs.append(('replay', [bin_dir/'leanchecker.exe', '-v', args.module]))
mem = ctypes.WinDLL('psapi').GetProcessMemoryInfo
mem.argtypes = [wintypes.HANDLE, ctypes.POINTER(MemoryCounters), wintypes.DWORD]
ptimes = ctypes.WinDLL('kernel32').GetProcessTimes
ptimes.argtypes = [wintypes.HANDLE] + [ctypes.POINTER(wintypes.FILETIME)]*4
for step, cmd in jobs:
    t = time.monotonic()
    peak = 0
    with (here/f'{args.module}.{step}.log').open('wb') as out:
        p = subprocess.Popen(cmd, cwd=here, env=env, stdout=out, stderr=subprocess.STDOUT)
        handle = wintypes.HANDLE(int(p._handle))
        while p.poll() is None:
            m = MemoryCounters()
            m.cb = ctypes.sizeof(m)
            if mem(handle,ctypes.byref(m),m.cb):
                peak=max(peak,m.PeakWorkingSetSize)
            time.sleep(0.15)
        times=[wintypes.FILETIME() for _ in range(4)]
        assert ptimes(handle,*(ctypes.byref(t) for t in times))
    cpu=sum(t.dwLowDateTime+(t.dwHighDateTime<<32) for t in times[2:])/1e7
    stats[step]={'exit':p.returncode,'seconds':round(time.monotonic()-t,2),'cpu_seconds':round(cpu,3),
                 'peak_working_set_bytes':peak}
    (here/(args.module+'.json')).write_text(json.dumps(stats,indent=2)+'\n',encoding='utf-8')
    print(step,stats[step],flush=True)
    if p.returncode:
        raise SystemExit(p.returncode)

"""Compile or replay a mask module with the pinned Lean 4.36.0 toolchain."""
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

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "compact-prefix"))
from bench_checkpoint import MemoryCounters

sys.stdout.reconfigure(encoding="utf-8", errors="replace")

parser = argparse.ArgumentParser()
parser.add_argument("module")
parser.add_argument("--replay", action="store_true")
parser.add_argument("--mathlib", action="store_true", help="Include pinned Mathlib and checked H1Logic")
args = parser.parse_args()
assert args.module.isidentifier()
source = HERE / (args.module + ".lean")
bin_dir = Path.home() / ".elan/toolchains/leanprover--lean4---v4.36.0/bin"
stats = {"module": args.module, "lean": "4.36.0", "source_sha256": hashlib.sha256(source.read_bytes()).hexdigest()}
packages = HERE.parents[2] / "goldbach-work/lean/.lake/packages"
paths = [HERE, HERE.parent / "compact-prefix"]
if args.mathlib:
    paths.extend([HERE.parent / "candidate/checked", HERE.parent / "compact-small-sieve",
                  *(p for p in packages.glob("*/.lake/build/lib/lean") if p.is_dir())])
lean_path = os.pathsep.join(map(str, paths))
jobs = [("compile", [bin_dir / "lean.exe", "-j1", "-o", source.with_suffix(".olean"), source.name])]
if args.replay:
    jobs.append(("replay", [bin_dir / "leanchecker.exe", "-v", args.module]))
pm = ctypes.WinDLL("psapi").GetProcessMemoryInfo
pm.argtypes = [wintypes.HANDLE, ctypes.POINTER(MemoryCounters), wintypes.DWORD]
pt = ctypes.WinDLL("kernel32").GetProcessTimes
pt.argtypes = [wintypes.HANDLE] + [ctypes.POINTER(wintypes.FILETIME)] * 4
for operation, cmd in jobs:
    log = HERE / f"{args.module}.{operation}.log"
    with log.open("wb") as out:
        start = time.monotonic()
        p = subprocess.Popen(cmd, cwd=HERE, env=dict(os.environ, LEAN_PATH=lean_path), stdout=out, stderr=subprocess.STDOUT)
        handle = wintypes.HANDLE(int(p._handle))
        peak = 0
        while p.poll() is None:
            memory = MemoryCounters()
            memory.cb = ctypes.sizeof(memory)
            if pm(handle, ctypes.byref(memory), memory.cb):
                peak = max(peak, memory.PeakWorkingSetSize)
            time.sleep(0.15)
        times = [wintypes.FILETIME() for _ in range(4)]
        have_cpu = pt(handle, *(ctypes.byref(t) for t in times))
        ticks = lambda t: t.dwLowDateTime + (t.dwHighDateTime << 32)
        stats[operation] = {
            "exit": p.returncode, "seconds": round(time.monotonic() - start, 2),
            "cpu_seconds": round(sum(map(ticks, times[2:])) / 1e7, 3) if have_cpu else None,
            "peak_working_set_bytes": peak}
    (HERE / (args.module + ".json")).write_text(json.dumps(stats, indent=2) + "\n", encoding="utf-8")
    print(operation, stats[operation], flush=True)
    if p.returncode:
        print(log.read_text(encoding="utf-8", errors="replace")[-4000:], flush=True)
        raise SystemExit(p.returncode)

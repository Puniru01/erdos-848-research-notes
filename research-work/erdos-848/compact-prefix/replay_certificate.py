"""Replay a checked certificate and record the exact input hash and resource use."""
import argparse
import ctypes
from ctypes import wintypes
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import subprocess
import time

from bench_checkpoint import MemoryCounters


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("module", choices=["FareySquare", "FareySeeds", "LargeDiagonal",
                                          "LargeCertificate", "CoverageRuntime", "MaskCoverage",
                                          "MarkBytes", "HotCertificate", "PeriodicResidues",
                                          "DensePeriods", "DenseTenth", "DenseRest", "DenseBlocks",
                                          "DenseSound", "ColdCheck", "FullCoverage"])
    args = parser.parse_args()
    here = Path(__file__).resolve().parent
    packages = here.parents[2] / "goldbach-work/lean/.lake/packages"
    paths = [here, here.parent / "compact-mask", here.parent / "compact-small-sieve"]
    paths += [p for p in packages.glob("*/.lake/build/lib/lean") if p.is_dir()]
    checker = Path.home() / ".elan/toolchains/leanprover--lean4---v4.36.0/bin/leanchecker.exe"
    source = here / (args.module + ".lean")
    mem = ctypes.WinDLL("psapi").GetProcessMemoryInfo
    mem.argtypes = [wintypes.HANDLE, ctypes.POINTER(MemoryCounters), wintypes.DWORD]
    cpu = ctypes.WinDLL("kernel32").GetProcessTimes
    cpu.argtypes = [wintypes.HANDLE] + [ctypes.POINTER(wintypes.FILETIME)] * 4
    started = time.monotonic()
    record = dict(lean="4.36.0", module=args.module,
                  started_utc=datetime.now(timezone.utc).isoformat(),
                  source_sha256=hashlib.sha256(source.read_bytes()).hexdigest(),
                  olean_sha256=hashlib.sha256(source.with_suffix(".olean").read_bytes()).hexdigest())
    peak = 0
    with (here / (args.module + ".replay.log")).open("wb") as log:
        with subprocess.Popen([checker, "-v", args.module], cwd=here, stdout=log,
                              stderr=subprocess.STDOUT,
                              env=dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, paths)))) as proc:
            handle = wintypes.HANDLE(int(proc._handle))
            while proc.poll() is None:
                counters = MemoryCounters()
                counters.cb = ctypes.sizeof(counters)
                if mem(handle, ctypes.byref(counters), counters.cb):
                    peak = max(peak, counters.PeakWorkingSetSize)
                time.sleep(0.2)
            times = [wintypes.FILETIME() for _ in range(4)]
            ok = cpu(handle, *(ctypes.byref(t) for t in times))
            seconds = sum(t.dwLowDateTime + (t.dwHighDateTime << 32) for t in times[2:]) / 1e7
            record.update(exit=proc.returncode, seconds=round(time.monotonic()-started, 2),
                          cpu_seconds=round(seconds, 3) if ok else None, peak_working_set_bytes=peak)
    (here / (args.module + ".replay.json")).write_text(json.dumps(record, indent=2) + "\n",
                                                       encoding="utf-8")
    print(json.dumps(record), flush=True)
    raise SystemExit(record["exit"])


if __name__ == "__main__":
    main()

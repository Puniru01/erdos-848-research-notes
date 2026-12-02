"""Replay one upstream prefix checkpoint using only Lean core computation."""
import argparse
import ast
import ctypes
from ctypes import wintypes
import hashlib
import json
import math
import os
from pathlib import Path
import re
import subprocess
import time


class MemoryCounters(ctypes.Structure):
    _fields_ = [("cb", wintypes.DWORD), ("PageFaultCount", wintypes.DWORD),
                *((n, ctypes.c_size_t) for n in ("PeakWorkingSetSize", "WorkingSetSize",
                    "QuotaPeakPagedPoolUsage", "QuotaPagedPoolUsage", "QuotaPeakNonPagedPoolUsage",
                    "QuotaNonPagedPoolUsage", "PagefileUsage", "PeakPagefileUsage"))]


def grouped_engine(engine):
    """Share the large primorial contraction among the 23 diagonals of a step."""
    live_offsets = [i for i in range(1,26) if i not in (7,18)]
    def balanced(items):
        if len(items)==1:
            return items[0]
        k=len(items)//2
        return f"({balanced(items[:k])} * {balanced(items[k:])})"
    product=balanced([f"(diagonal (base + {i}))" for i in live_offsets])
    helpers=("def diagonal (v : Nat) : Nat := v * v + 1\n\n"
             f"def groupBasis (base : Nat) : Nat := Nat.gcd P1 {product}\n\n")
    engine=engine.replace("def stepOth (v : Nat)", "def stepOth (v small : Nat)")
    engine=engine.replace("match fastSqSelf v with", "match fastSqSelf v small with")
    engine=engine.replace("def step25 ",helpers+"def step25 ")
    engine=engine.replace("  let W := stepOth (base + 1) W",
                          "  let small := groupBasis base\n  let W := stepOth (base + 1) W")
    return re.sub(r"stepOth \(base \+ (\d+)\) W",r"stepOth (base + \1) small W",engine)


def subcheckpoint(h1,chunk,steps):
    """Compute a shorter test's proposed end state. Lean checks the result."""
    value=lambda pattern: re.search(pattern,h1,re.MULTILINE)[1]
    pa=int(value(r"^def PA : Nat := (0x[0-9a-f]+)$"),16)
    p1=int(value(r"^def P1 : Nat := (0x[0-9a-f]+)$"),16)
    rows=ast.literal_eval(value(rf"^private def W{chunk-1} : .* := (\[.*\])$"))
    start=25 if chunk==1 else (chunk-1)*50000
    def sqcheck(m):
        return (m%7 in (1,2,4) and m%11 in (1,3,4,5,9) and m%13 in (1,3,4,9,10,12)
                and m%17 in (1,2,4,8,9,13,15,16) and math.isqrt(m)**2==m)
    def free(n,diag):
        g=math.gcd(n,p1 if diag else pa)
        m=n//g
        if math.gcd(g,m)!=1: return False
        if m<855621001: return True
        r=m%120%48
        if diag:
            return r>2 or not sqcheck(m//2 if m%2==0 else m)
        return r!=1 or not sqcheck(m)
    def cmp(x, ys): return all(free(x*y+1,False) for y in ys)
    for v in range(start+1,start+25*steps+1):
        if v%25==7:
            rows=([(0,[v])]+rows)[:24]
        elif v%25==18:
            first,c0=rows[0]
            assert first==0
            if cmp(v,c0): rows[0]=(v,c0)
            else:
                i=next(i for i,(e,c) in enumerate(rows[1:],1) if e and cmp(e,c0) and cmp(v,c))
                w,c=rows[i]
                rows[0]=(w,c0); rows[i]=(v,c)
        elif not free(v*v+1,True):
            i=next(i for i,(e,c) in enumerate(rows) if (e==0 or free(e*v+1,False)) and cmp(v,c))
            e,c=rows[i]; rows[i]=(e,[v]+c)
    return start,str(rows)


def replay(chunk, max_seconds, memory_mib, mode, grouped=False, steps=None, proof="decide", short=False):
    work = Path(__file__).resolve().parent
    h1 = (work.parent/"alternatives/H1.lean").read_text(encoding="utf-8")
    def span(start, stop):
        i = h1.index(start)
        return h1[i:h1.index(stop,i)].rstrip()
    def line(pattern):
        return re.search(pattern,h1,re.MULTILINE)[0]
    sf=span("def isSqCheck", "private lemma mod7_sq")
    engine=span("def cmp ", "-- ===================")
    if grouped:
        sf=sf.replace("fastSqSelf (v : Nat)", "fastSqSelf (v small : Nat)").replace("Nat.gcd n P1","Nat.gcd n small")
        engine=grouped_engine(engine)
    if short:
        sf=sf.replace("let g := Nat.gcd n PA","if n % 4 == 0 || n % 9 == 0 then false else\n  let g := Nat.gcd n PA")
    last=line(rf"^private def W{chunk} : .+$")
    equality=line(rf"^private lemma chk{chunk} : .+$").replace("private lemma","theorem")
    if steps is not None:
        start,state=subcheckpoint(h1,chunk,steps)
        last=f"private def W{chunk} : List (Nat × List Nat) := {state}"
        equality=f"theorem chk{chunk} : run25 W{chunk-1} {start} {steps} = W{chunk} := by decide +kernel"
    if proof=="rfl": equality=equality.replace("by decide +kernel",f"Eq.refl W{chunk}")
    terms = ["import Init.Data.Nat.Sqrt", "namespace PrefixCheckpoint",
             line(r"^def PA : Nat := .+$"), line(r"^def P1 : Nat := .+$"),
             sf,engine,
             line(rf"^private def W{chunk-1} : .+$"),last]
    if mode!="baseline":
        terms += ["set_option maxRecDepth 200000 in", "set_option maxHeartbeats 0 in",
                  equality,
                  f"#print axioms chk{chunk}"]
    terms.append("end PrefixCheckpoint")
    name = f"Checkpoint{chunk:03d}"+(f"Steps{steps}" if steps is not None else "")
    name+=("Group" if grouped else "")+("Short" if short else "")+("Rfl" if proof=="rfl" else "")
    name+=("Baseline" if mode=="baseline" else "")
    src = work/(name+".lean")
    source="\n\n".join(terms)+"\n"
    if mode!="kernel":
        src.write_text(source,encoding="utf-8")
    else:
        assert src.read_text(encoding="utf-8")==source
    lean = Path.home()/".elan/toolchains/leanprover--lean4---v4.36.0/bin/lean.exe"
    run_name=name+("Replay" if mode=="kernel" else "")
    log = work/(run_name+".log")
    psapi = ctypes.WinDLL("psapi")
    psapi.GetProcessMemoryInfo.argtypes = [wintypes.HANDLE, ctypes.POINTER(MemoryCounters), wintypes.DWORD]
    kernel32=ctypes.WinDLL("kernel32")
    kernel32.GetProcessTimes.argtypes=[wintypes.HANDLE]+[ctypes.POINTER(wintypes.FILETIME)]*4
    start = time.monotonic()
    cutoff = None
    peak = 0
    with log.open("wb") as f:
        cmd = ([lean, "-o", f"{name}.olean", src.name] if mode!="kernel"
               else [lean.with_name("leanchecker.exe"), "-v", name])
        p = subprocess.Popen(cmd, cwd=work, env=dict(os.environ,LEAN_PATH=str(work)),
                             stdout=f,stderr=subprocess.STDOUT)
        while p.poll() is None:
            m = MemoryCounters(); m.cb = ctypes.sizeof(m)
            if psapi.GetProcessMemoryInfo(wintypes.HANDLE(int(p._handle)),ctypes.byref(m),m.cb):
                peak=max(peak,m.PeakWorkingSetSize)
            if peak > memory_mib*1024**2 or time.monotonic()-start>max_seconds:
                cutoff="RSS limit" if peak>memory_mib*1024**2 else "time limit"
                p.terminate()
                break
            time.sleep(0.15)
        p.wait()
        times=[wintypes.FILETIME() for _ in range(4)]
        time_ok=kernel32.GetProcessTimes(wintypes.HANDLE(int(p._handle)),*(ctypes.byref(x) for x in times))
        ticks=lambda t: t.dwLowDateTime+(t.dwHighDateTime<<32)
        cpu=round(sum(map(ticks,times[2:]))/1e7,3) if time_ok else None
    record = {"checkpoint":chunk,"upstream_sha256":hashlib.sha256(h1.encode()).hexdigest(),
              "source_bytes":src.stat().st_size,"exit":p.returncode, "stop":cutoff,
              "mode":mode, "grouped":grouped, "steps":steps, "proof":proof, "short":short,
              "elapsed_seconds":round(time.monotonic()-start,2),
              "cpu_seconds":cpu,"peak_working_set_bytes":peak}
    (work/(run_name+".json")).write_text(json.dumps(record,indent=2)+"\n",encoding="utf-8")
    print(json.dumps(record))
    print(log.read_text(encoding="utf-8",errors="replace")[-1400:])


if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("chunk",type=int,choices=range(1,101))
    ap.add_argument("--seconds",type=int,default=240)
    ap.add_argument("--memory-mib",type=int,default=600)
    ap.add_argument("--mode",choices=["compile","baseline","kernel"],default="compile")
    ap.add_argument("--grouped",action="store_true")
    ap.add_argument("--steps",type=int)
    ap.add_argument("--proof",choices=["decide","rfl"],default="decide")
    ap.add_argument("--short",action="store_true")
    a=ap.parse_args()
    replay(a.chunk,a.seconds,a.memory_mib,a.mode,a.grouped,a.steps,a.proof,a.short)

"""Run a recorded full-file compile or independent replay in the pinned environment."""
import argparse
from datetime import datetime, timezone, timedelta
import hashlib
import json
import os
from pathlib import Path
import subprocess
import time


folder = Path(__file__).resolve().parent
workspace = folder.parents[2]
project = workspace / "research-work/erdos-848-checkout/lean"
source = project / "Conjectures/Erdos/P848.lean"
packages = workspace / "goldbach-work/lean/.lake/packages"
binary = Path.home() / ".elan/toolchains/leanprover--lean4---v4.36.0/bin"
out = folder / "full-build"
artifact = out / "Conjectures/Erdos/P848.olean"
artifact.parent.mkdir(parents=True, exist_ok=True)
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--replay", action="store_true")
parser.add_argument("--seconds", type=int, default=1800)
args = parser.parse_args()
revision = subprocess.check_output(["git", "-C", str(packages / "mathlib"), "rev-parse", "HEAD"], text=True).strip()
assert revision == "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
digest = hashlib.sha256(source.read_bytes()).hexdigest()
env = dict(os.environ)
env["LEAN_PATH"] = os.pathsep.join(map(str, [out, *sorted(packages.glob("*/.lake/build/lib/lean"))]))
env["PATH"] = str(binary) + os.pathsep + env["PATH"]
mode = "replay" if args.replay else "compile"
record = out / f"{digest}.{mode}.json"
log = out / f"{digest}.{mode}.log"
if args.replay:
    compiled = json.loads((out / f"{digest}.compile.json").read_text(encoding="utf8"))
    assert compiled["exit"] == 0 and artifact.exists()
    assert hashlib.sha256(artifact.read_bytes()).hexdigest() == compiled["olean_sha256"]
    command = [str(binary / "leanchecker.exe"), "-v", "Conjectures.Erdos.P848"]
    cwd = out
else:
    command = [str(binary / "lean.exe"), "--threads=1", "--tstack=65536", "--json", "-DElab.async=false", "-DmaxErrors=10",
               "--root=" + str(project), "-o", str(artifact), str(source)]
    cwd = project
result = {
    "mode": mode, "source_sha256": digest, "source_bytes": source.stat().st_size,
    "mathlib": revision, "argv": command, "timeout_seconds": args.seconds,
    "started_at": datetime.now(timezone(timedelta(hours=8))).isoformat(timespec="seconds"),
    "log": str(log),
}


def save():
    record.write_text(json.dumps(result, indent=2) + "\n", encoding="utf8")


assert not record.exists(), "An execution record already exists for this source and mode"
save()
print("START", mode, digest, "limit", args.seconds, flush=True)
start = time.monotonic()
with log.open("wb") as output:
    try:
        code = subprocess.run(command, cwd=cwd, env=env, stdout=output, stderr=subprocess.STDOUT,
                              timeout=args.seconds).returncode
    except subprocess.TimeoutExpired:
        code = "timeout"
result.update(exit=code, elapsed_seconds=round(time.monotonic() - start, 2), log_bytes=log.stat().st_size)
assert hashlib.sha256(source.read_bytes()).hexdigest() == digest, "Source changed during verification"
if code == 0 and artifact.exists():
    result["olean_sha256"] = hashlib.sha256(artifact.read_bytes()).hexdigest()
save()
print(json.dumps(result), flush=True)

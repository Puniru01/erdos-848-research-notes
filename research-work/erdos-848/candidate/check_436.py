"""Compile one candidate module using only the pinned Mathlib and local outputs."""
import argparse
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import time

here = Path(__file__).resolve().parent
packages = here.parents[2] / "goldbach-work/lean/.lake/packages"
bin_dir = Path.home() / ".elan/toolchains/leanprover--lean4---v4.36.0/bin"
build = here / "checked"
build.mkdir(exist_ok=True)
parser = argparse.ArgumentParser()
parser.add_argument("module")
parser.add_argument("--replay", action="store_true")
parser.add_argument("--jobs", type=int, choices=(1, 2, 3, 4), default=1)
args = parser.parse_args()
if not args.module.isidentifier():
    parser.error("Expected a single Lean module name")
source = here / (args.module + ".lean")
obj = build / (args.module + ".olean")
revision = subprocess.check_output(["git", "-C", packages / "mathlib", "rev-parse", "HEAD"], text=True).strip()
assert revision == "fc4f59e577feb1a4956671bc04ac18aaaf8cd842", revision
env = dict(os.environ)
env["LEAN_PATH"] = os.pathsep.join(map(str, [build, *(p for p in packages.glob("*/.lake/build/lib/lean") if p.is_dir())]))
env["PATH"] = str(bin_dir) + os.pathsep + env["PATH"]
result = {"mathlib": revision, "source_sha256": hashlib.sha256(source.read_bytes()).hexdigest(),
          "jobs": args.jobs, "started_utc": datetime.now(timezone.utc).isoformat(),
          "compile_timeout_seconds": 1800, "replay_timeout_seconds": 1200}
receipt = build / f"{args.module}.json"
if receipt.is_file():
    previous = json.loads(receipt.read_text(encoding="utf-8"))
    key = previous.get("compile", {}).get("finished_utc", previous.get("started_utc", "previous"))
    key = key.replace(":", "-").replace("+", "_")
    history = build / "history" / args.module / key
    history.mkdir(parents=True, exist_ok=True)
    shutil.copy2(receipt, history / receipt.name)
    for old_log in build.glob(f"{args.module}.*.log"):
        shutil.copy2(old_log, history / old_log.name)
receipt.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
steps = [("compile", [bin_dir / "lean.exe", f"-j{args.jobs}", "-o", obj, source.name], 1800)]
if args.replay:
    steps.append(("replay", [bin_dir / "leanchecker.exe", "-v", args.module], 1200))
for step, cmd, timeout in steps:
    start = time.monotonic()
    with (build / f"{args.module}.{step}.log").open("wb") as out:
        try:
            code = subprocess.run(cmd, cwd=here, env=env, stdout=out, stderr=subprocess.STDOUT,
                                  timeout=timeout).returncode
        except subprocess.TimeoutExpired:
            code = "timeout"
    result[step] = {"exit": code, "seconds": round(time.monotonic() - start, 2),
                    "finished_utc": datetime.now(timezone.utc).isoformat()}
    receipt.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    print(step, result[step], flush=True)
    if code != 0:
        raise SystemExit(1)

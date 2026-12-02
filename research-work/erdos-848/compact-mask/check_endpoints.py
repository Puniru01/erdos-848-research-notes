"""Check a chosen series of complete 50,000-point checkpoints, one Lean process at a time."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
parser = argparse.ArgumentParser()
parser.add_argument("indices", nargs="+", help="Checkpoint numbers or inclusive ranges, such as 1 20-30 100")
parser.add_argument("--compile-only", action="store_true")
parser.add_argument("--batches", action="store_true", help="Check ten-checkpoint modules indexed 0 through 9")
args = parser.parse_args()
selected = []
for token in args.indices:
    ends = list(map(int, token.split("-")))
    lo, hi = (ends[0], ends[0]) if len(ends) == 1 else ends
    bottom, top = (0, 9) if args.batches else (1, 100)
    if not bottom <= lo <= hi <= top:
        parser.error(f"Indices must be from {bottom} through {top}")
    selected.extend(range(lo, hi + 1))


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


dependencies = {name: sha(HERE / (name + ".lean")) for name in
                ("MaskRuntime848", "MaskSound848", "MaskRange848", "PackedMarks848", "MaskCheckData848")}
cache = HERE / "endpoint-checks.json"
records = json.loads(cache.read_text(encoding="utf-8")) if cache.exists() else {}
for index in dict.fromkeys(selected):
    name = f"MaskBatch{index:02}" if args.batches else f"MaskEnd{index:03}"
    signature = {"source": sha(HERE / (name + ".lean")), "dependencies": dependencies}
    old = records.get(name, {})
    receipt = HERE / (name + ".json")
    final = "compile" if args.compile_only else "replay"
    if old.get("signature") == signature and (HERE / (name + ".olean")).is_file() and receipt.is_file():
        if json.loads(receipt.read_text(encoding="utf-8")).get(final, {}).get("exit") == 0:
            print(name + " already checked for these sources", flush=True)
            continue
    command = [sys.executable, HERE / "check.py", name]
    if not args.compile_only:
        command.append("--replay")
    subprocess.run(command, cwd=HERE, check=True)
    records[name] = {"signature": signature, "receipt": name + ".json"}
    cache.write_text(json.dumps(records, indent=2) + "\n", encoding="utf-8")

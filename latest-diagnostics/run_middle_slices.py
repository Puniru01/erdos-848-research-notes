"""Compile small source slices from the submitted middle proof and capture diagnostics."""
from datetime import datetime, timedelta, timezone
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time


FOLDER = Path(__file__).resolve().parent
WORKSPACE = FOLDER.parents[2]
SUBMITTED = WORKSPACE / "research-work/erdos-848-checkout/lean/Conjectures/Erdos/P848.lean"
LEAN = Path.home() / ".elan/toolchains/leanprover--lean4---v4.36.0/bin/lean.exe"
PACKAGES = WORKSPACE / "goldbach-work/lean/.lake/packages"
EXPECTED_SHA256 = "6b0e842360b0a62f264056b42bbc0921fda76c4359ea5e40cf9df2768d02704d"
EXPECTED_MATHLIB = "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
TZ = timezone(timedelta(hours=8))
OUT = FOLDER / "middle-slices"
OUT.mkdir(exist_ok=True)
START = time.monotonic()
DEADLINE = START + 1120
REPAIR = sys.argv[1:] == ["--repair"]
REPORT = OUT / ("repair-results.json" if REPAIR else "results.json")

submitted_bytes = SUBMITTED.read_bytes()
assert sha256(submitted_bytes).hexdigest() == EXPECTED_SHA256
source = submitted_bytes.decode("utf8")
head = source.split("\n\n", 1)[0]
mid = source.split("namespace Middle848\n", 1)[1].split("\nstructure VerifiedEngine where", 1)[0]
declaration = re.compile(r"(?m)^(?:private )?(?:lemma|def|theorem|abbrev) (\S+)")
matches = list(declaration.finditer(mid))
classical_at = mid.index("open scoped Classical")
frames = {}
for index, match in enumerate(matches):
    end_index = matches[index + 1].start() if index + 1 < len(matches) else len(mid)
    name = match[1]
    assert name not in frames and name != ""
    block = mid[match.start():end_index].replace("open scoped Classical\n", "").strip()
    frames[name] = (match.start(), block)

start_module = """namespace Middle848
open scoped BigOperators Finset Nat.Prime
namespace OMA.P_Erdos848_R1_H2_R1_H1
open Finset
"""
end_module = "\nend OMA.P_Erdos848_R1_H2_R1_H1\nend Middle848\n"
journal = {
    "started_at": datetime.now(TZ).isoformat(timespec="seconds"),
    "submitted_source_sha256": EXPECTED_SHA256,
    "mathlib": EXPECTED_MATHLIB,
    "budget_seconds": 1120,
    "steps": {},
}
revision = subprocess.check_output(["git", "-C", str(PACKAGES / "mathlib"), "rev-parse", "HEAD"], text=True).strip()
assert revision == EXPECTED_MATHLIB
env = dict(os.environ)
env["LEAN_PATH"] = os.pathsep.join(map(str, [OUT, *sorted(PACKAGES.glob("*/.lake/build/lib/lean"))]))
env["PATH"] = str(LEAN.parent) + os.pathsep + env["PATH"]


def save():
    REPORT.write_text(json.dumps(journal, indent=2) + "\n", encoding="utf8")


def render(blocks, imports):
    body = []
    for position, block in blocks:
        if position >= classical_at and "open scoped Classical" not in body:
            body.append("open scoped Classical")
        body.append(block)
    return imports + "\n\n" + start_module + "\n" + "\n\n".join(body) + end_module


def run(name, text, limit, *, compiled=False):
    data = text.encode("utf8")
    lean_file = OUT / f"{name}.lean"
    lean_file.write_bytes(data)
    limit = min(limit, int(DEADLINE - time.monotonic()))
    if limit <= 0:
        return "budget_exhausted"
    argv = [str(LEAN), "--threads=3", "--tstack=65536", "--json"]
    if compiled:
        argv.extend(["-o", f"{name}.olean"])
    argv.append(lean_file.name)
    record = {
        "source_sha256": sha256(data).hexdigest(),
        "source_bytes": len(data),
        "timeout_seconds": limit,
        "started_at": datetime.now(TZ).isoformat(timespec="seconds"),
    }
    journal["steps"][name] = record
    save()
    start = time.monotonic()
    log = OUT / f"{name}.log"
    print("START", name, len(data), "bytes", "limit", limit, flush=True)
    with log.open("wb") as output:
        try:
            code = subprocess.run(argv, cwd=OUT, env=env, stdout=output, stderr=subprocess.STDOUT,
                                  timeout=limit).returncode
        except subprocess.TimeoutExpired:
            code = "timeout"
    record.update(exit=code, elapsed_seconds=round(time.monotonic() - start, 2), log_bytes=log.stat().st_size)
    save()
    print("FINISH", name, code, record["elapsed_seconds"], "seconds", record["log_bytes"], "log bytes", flush=True)
    return code


if REPAIR:
    baseline = json.loads((OUT / "results.json").read_text(encoding="utf8"))
    elapsed = (datetime.now(TZ) - datetime.fromisoformat(baseline["started_at"])).total_seconds()
    DEADLINE = START + max(0, 1120 - elapsed)
    journal["budget_seconds"] = round(DEADLINE - START, 2)
    repair_re = re.compile(r"(?m)^(\s*\(by decide\) (?:\(D_\w+_nd\.filter _\)|D_\w+_nd) )\(by simp \[h4b\]\)( cert_\w+ S )")
    fixed, count = repair_re.subn(r"\1(by simp [h4b] <;> decide +kernel)\2", source)
    assert count == 21
    import difflib
    import runpy
    checkout = WORKSPACE / "research-work/erdos-848-checkout"
    guard = runpy.run_path(str(checkout / "tools/goldbach.py"))
    data = fixed.encode("utf8")
    guard["local_check_proof"](data, {"imports": []}, checkout)
    (OUT / "P848-repair.lean").write_bytes(data)
    patch = "".join(difflib.unified_diff(
        source.splitlines(keepends=True), fixed.splitlines(keepends=True),
        "a/lean/Conjectures/Erdos/P848.lean", "b/lean/Conjectures/Erdos/P848.lean",
    ))
    (OUT / "prime-factor-inequalities.patch").write_bytes(patch.encode("utf8"))
    journal["candidate"] = {"sha256": sha256(data).hexdigest(), "changed_calls": count, "static_guard": "passed"}
    save()

small_names = ["isQRBool", "isQRBool_of_eq", "div_sqfree_and_bound", "div_mod4_eq_one_of_four_dvd"]
target_position, target = frames["large_any_even_impl"]
base_intro = target[:target.index(" := by")].split(" :\n", 1)[0]
start_local = target.index("  have hDmem_base :")
end_local = target.index("  refine ⟨fun h10 hK", start_local)
hDmem = target[start_local:end_local].rstrip()
hDmem_type, hDmem_tactic = hDmem.removeprefix("  have hDmem_base :").split(" := by", 1)
standalone = base_intro.replace("large_any_even_impl", "diagnose_dmem_base") + " :" + hDmem_type + " := by\n"
standalone += "  have hb_le : b ≤ N := (Finset.mem_Icc.mp hb).2\n"
standalone += "\n".join(line[2:] for line in hDmem_tactic.split("\n")[1:])
narrow = "\n".join("import " + x for x in (
    "Mathlib.Data.Nat.Squarefree", "Mathlib.FieldTheory.Finite.Basic",
    "Mathlib.Order.Interval.Finset.Nat", "Mathlib.Tactic.Linarith",
    "Mathlib.Tactic.Push", "Mathlib.Tactic.Ring",
))
small_blocks = [frames[n] for n in small_names] + [(target_position, standalone)]
small_text = render(small_blocks, narrow)
if not REPAIR:
    code = run("P848ParityLocal", small_text, 200)
    if code != 0 and code != "timeout":
        with (OUT / "P848ParityLocal.log").open(encoding="utf8", errors="replace") as log:
            excerpt = log.read(4500)
        print(excerpt, flush=True)

# Use explicit dependencies of the original lemma, omitting unrelated prime counting and cases.
references = {name: re.compile(r"(?<![\w'])" + re.escape(name) + r"(?![\w'])") for name in frames}
needed = ({"large_any_even_impl", "large_any_odd_impl", "large_mod25_cop_impl",
           "large_mod25_div3_impl", "large_mod25_even_impl"} if REPAIR else {"large_any_even_impl"})
worklist = list(needed)
while worklist:
    current = worklist.pop()
    position, text = frames[current]
    deps = {name for name, regex in references.items()
            if frames[name][0] < position and regex.search(text)}
    worklist.extend(deps - needed)
    needed.update(deps)
journal["explicit_dependency_slice"] = [n for n in frames if n in needed]
save()
selected = [frames[n] for n in frames if n in needed]
if any("Erdos848PrimeSum." in text for _, text in selected):
    prefix = source.split("namespace Erdos848PrimeSum\n", 1)[1].split("\nend Erdos848PrimeSum", 1)[0]
    head += "\n\nnamespace Erdos848PrimeSum\n" + prefix + "\nend Erdos848PrimeSum"
if REPAIR:
    selected = [(position, repair_re.sub(r"\1(by simp [h4b] <;> decide +kernel)\2", text))
                for position, text in selected]
    assert sum(text.count("(by simp [h4b] <;> decide +kernel)") for _, text in selected) == 21
    run("P848MiddleCasesRepaired", render(selected, head), 880, compiled=True)
else:
    run("P848ParityExact", render(selected, head), 880, compiled=True)

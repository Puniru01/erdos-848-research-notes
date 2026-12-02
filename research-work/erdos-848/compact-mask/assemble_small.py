"""Inline the checked low-range components and their finite certificates."""
import argparse
import hashlib
import importlib.util
import json
import re
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
SEARCH = (HERE, ROOT / "compact-prefix", ROOT / "compact-small-sieve", ROOT / "candidate")


def module_file(name):
    for folder in SEARCH:
        candidate = folder / (name + ".lean")
        if candidate.is_file():
            return candidate
    raise FileNotFoundError(name)


def load_python(name, file):
    spec = importlib.util.spec_from_file_location(name, file)
    obj = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(obj)
    return obj


def write(file, text):
    file.write_text(text, encoding="utf-8", newline="\n")
    return {"file": file.name, "bytes": file.stat().st_size, "sha256": hashlib.sha256(file.read_bytes()).hexdigest()}


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--base", type=Path, default=ROOT / "candidate/Candidate848.lean")
    args = parser.parse_args()
    assembly = load_python("low_assembly", ROOT / "alternatives/assemble_compact.py")
    guard = load_python("goldbach_guard", assembly.CHECKOUT / "tools/goldbach.py")
    dest = HERE / "inline"
    dest.mkdir(exist_ok=True)
    seen = set()
    out = []
    dependencies = {}
    required_imports = set()

    def include(name):
        if name in seen:
            return
        f = module_file(name)
        source = f.read_text(encoding="utf-8")
        for dep in re.findall(r"(?m)^import ([\w.]+)\s*$", source):
            if dep.split(".")[0] == "Mathlib":
                required_imports.add(dep)
            elif dep == "Init.Data.Nat.Bitwise.Lemmas":
                required_imports.add("Mathlib.Data.Nat.Bitwise")
            elif dep == "Init.Data.Nat.Sqrt":
                required_imports.add("Mathlib.Data.Nat.Sqrt")
            elif dep.split(".")[0] not in ("Init", "Std", "Lean"):
                include(dep)
        source = re.sub(r"(?m)^(?:import |#print axioms )[^\n]*\n?", "", source)
        text = assembly.drop_comments(source)
        # The generated certificate modules set elaboration limits for whole
        # families. Preserve these limits at each declaration for the desk format.
        global_opts = re.findall(r"(?m)^set_option (?:maxRecDepth|maxHeartbeats) [0-9]+$", text)
        if global_opts:
            if name not in ("HotCertificate", "DensePeriods", "DenseTenth", "DenseRest"):
                raise ValueError("Unexpected file-level options in " + name)
            for option in global_opts:
                text = text.replace(option + "\n", "")
            text = re.sub(r"(?m)^(?=(?:private )?(?:theorem|lemma|def) )",
                          "".join(option + " in\n" for option in global_opts), text)
        # Match the existing source's ordinary infix Nat remainder arithmetic.
        text = re.sub(r"(?<=[\w')])%(?=[\w(])", " % ", text)
        out.append("section\n\n" + text + "\n\nend")
        seen.add(name)
        dependencies[name] = hashlib.sha256(f.read_bytes()).hexdigest()

    include("FullCoverage")
    include("MaskPrefix848")
    tail = """theorem OMA.solution : OMA.R_Erdos848_erdos_848_R1.H1 := by
  intro n _ hn
  exact Erdos848R1H1.allSmall_masked (fun _ hj => Erdos848Coverage.global_mask_covers hj) n hn"""
    body = "\n\n".join([*out, tail]) + "\n"
    leaf = "import Mathlib\n\n" + body
    guard.local_check_proof(leaf.encode("utf-8"), {"imports": []}, assembly.CHECKOUT)
    base = args.base.read_text(encoding="utf-8")
    open_name, close_name = "namespace Small848\n", "\nend Small848"
    if base.count(open_name) != 1 or base.count(close_name) != 1:
        raise ValueError("Ambiguous Small848 section in candidate")
    pos = base.index(open_name) + len(open_name)
    after = base.index(close_name, pos)
    whole = base[:pos] + "\n" + body + base[after:]
    existing = set(re.findall(r"(?m)^import ([\w.]+)$", base))
    extra = sorted(required_imports - existing) if "Mathlib" not in existing else []
    if extra:
        whole = "".join(f"import {name}\n" for name in extra) + whole
    guard.local_check_proof(whole.encode("utf-8"), {"imports": []}, assembly.CHECKOUT)
    compiled, replayed = [], []
    for i in range(1, 101):
        for name in (f"MaskEnd{i:03}", f"MaskBatch{(i - 1) // 10:02}"):
            receipt = HERE / (name + ".json")
            if not receipt.exists():
                continue
            record = json.loads(receipt.read_text(encoding="utf-8"))
            if hashlib.sha256(module_file(name).read_bytes()).hexdigest() != record["source_sha256"]:
                continue
            if record.get("compile", {}).get("exit") == 0 and i not in compiled:
                compiled.append(i)
            if record.get("replay", {}).get("exit") == 0 and i not in replayed:
                replayed.append(i)
    result = {
        "leaf": write(dest / "Erdos848.erdos_848.R1.H1.lean", leaf),
        "assembled": write(dest / "Candidate848Masked.lean", whole),
        "base_sha256": hashlib.sha256(args.base.read_bytes()).hexdigest(),
        "official_guard": "passed",
        "added_mathlib_imports": extra,
        "shared_table_checkpoints_compiled": compiled,
        "shared_table_checkpoints_replayed": replayed,
        "whole_file_kernel_check": "pending",
        "modules": dependencies,
    }
    print(json.dumps({k: v for k, v in result.items() if k != "modules"}, indent=2))
    (dest / "assembly.json").write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")

"""Build one complete #848 source from the curated branches and the checked reductions."""
import argparse
from pathlib import Path
import hashlib
import json
import runpy


here = Path(__file__).resolve().parent
parts = here.parent / "alternatives/candidate"
checkout = here.parents[1] / "erdos-848-checkout"
source = (parts / "Candidate848.lean").read_text(encoding="utf-8")
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--integer-theta", action="store_true")
parser.add_argument("--masked", action="store_true", help="Use the segmented small-range proof")
args = parser.parse_args()
if args.masked:
    args.integer_theta = True


def span(text, start, stop):
    left = text.index(start)
    right = text.index(stop, left)
    return text[left:right].strip()


def import_header(filename):
    with filename.open(encoding="utf-8") as f:
        result = []
        for line in f:
            if not line.startswith("import "):
                break
            result.append(line.strip())
        return result


imports = import_header(here / "MiddlePort.lean") + import_header(here / "H1.lean")
imports += [line for line in import_header(here / "High2Port.lean") if line.startswith("import Mathlib.")]
if args.integer_theta:
    imports.remove("import Mathlib.NumberTheory.Chebyshev")
    imports += import_header(here / "IntegerTheta848.lean")
imports += ["import Mathlib." + mod for mod in [
    "Analysis.Complex.ExponentialBounds", "Analysis.Real.Sqrt", "Data.Nat.Count",
    "Combinatorics.Enumerative.InclusionExclusion",
    "Algebra.BigOperators.Field",
    "Algebra.Order.BigOperators.GroupWithZero.Finset",
    "NumberTheory.PrimeCounting", "NumberTheory.PrimesCongruentOne",
    "Tactic.FieldSimp", "Tactic.GCongr", "Tactic.NormNum.Prime",
]]
if args.masked:
    imports += ["import Mathlib." + mod for mod in [
        "Data.Int.ModEq", "Data.Nat.Bitwise", "Data.Nat.Prime.Int", "Data.Nat.Sqrt",
        "RingTheory.PrincipalIdealDomain",
    ]]
imports = sorted(set(imports))
assert "import Mathlib" not in imports
mathlib = here.parents[2] / "goldbach-work/lean/.lake/packages/mathlib/.lake/build/lib/lean"
for line in imports:
    assert (mathlib / (line[7:].replace(".", "/") + ".olean")).is_file(), line

header = span(source, "-- Adapted", "namespace Erdos848\n")
if "Copyright 2026 Guillaume Baud" not in header:
    header += "\n-- Copyright 2026 Guillaume Baud and the Left to Solve contributors."
    header += "\n-- Formal Conjectures statements copyright The Formal Conjectures Authors."
basis = (here / "BasisBridge848.lean").read_text(encoding="utf-8")
basis = basis[basis.index("namespace Erdos848\n"):].strip()
pieces = ["\n".join(imports), header, basis]
if args.integer_theta:
    integer_theta = (here / "IntegerTheta848.lean").read_text(encoding="utf-8")
    pieces.append(integer_theta[integer_theta.index("namespace Erdos848PrimeSum"):].strip())
    growth = (here / "Growth848.lean").read_text(encoding="utf-8")
    pieces.append(growth[growth.index("namespace Erdos848Growth"):].strip())
for label in ["High1848", "High2848", "High3848", "High4848", "Middle848", "Small848"]:
    part = (parts / (label + ".lean")).read_text(encoding="utf-8")
    assert part.startswith("import Basis848\n")
    if args.integer_theta and label == "High4848":
        shared = here.parent / "alternatives/shared-high"
        high3 = (parts / "High3848.lean").read_text(encoding="utf-8").split("\n", 1)[1].strip()
        assert high3 in (shared / "Candidate848.lean").read_text(encoding="utf-8")
        part = (shared / "High4848.lean").read_text(encoding="utf-8")
        assert part.startswith("import High3848\n")
    if label == "High2848":
        for residue, hypothesis in [(18, "h7"), (7, "h18")]:
            step = f"    rw [Nat.dvd_iff_mod_eq_zero,Nat.add_mod,Nat.mul_mod,ha,{hypothesis}]; decide)"
            assert part.count(step) == 1
            change = f"    change a % 25 = {residue} at ha\n"
            if change + step not in part:
                part = part.replace(step, change + step)
        part = part.replace("change 25*i+7 ∈ Icc 1 N ∧ (Nat.mod (25*i+7) 25)=7",
                            "change 25*i+7 ∈ Icc 1 N ∧ (25*i+7) % 25 = 7")
        if args.integer_theta:
            part = (here / "HighBothBridge848.lean").read_text(encoding="utf-8")
            assert part.startswith("import High1Port848\n")
    if args.integer_theta and label in ("High1848", "High3848", "High4848"):
        part = (here / "repairs" / (label + ".lean")).read_text(encoding="utf-8")
    if args.masked and label == "Small848":
        masked = here.parent / "compact-mask/inline/Erdos848.erdos_848.R1.H1.lean"
        fragment = masked.read_text(encoding="utf-8")
        assert fragment.startswith("import Mathlib\n")
        part = "import Basis848\n\nnamespace Small848\n\n" + fragment.split("\n", 1)[1] + "\nend Small848\n"
    if args.integer_theta:
        part = part.replace("open Real Chebyshev", "open Real Erdos848PrimeSum")
        for var in ("X", "N"):
            part = part.replace(f"Chebyshev.theta_le_log4_mul_x (x := ({var} : ℝ)) (by positivity)",
                                f"Erdos848PrimeSum.theta_le_log4_mul {var}")
        part = part.replace("theta_le_log4_mul_x (by positivity)", "theta_le_log4_mul _")
        part = part.replace("Chebyshev.theta_eq_sum_primesLE_log", "Erdos848PrimeSum.theta_eq_sum_primesLE_log")
        part = part.replace("Chebyshev.theta ((32768 : ℕ) : ℝ)", "Erdos848PrimeSum.θ 32768")
        part = part.replace("Chebyshev.theta (X : ℝ)", "Erdos848PrimeSum.θ X")
        part = part.replace("Chebyshev.theta N", "Erdos848PrimeSum.θ N")
        assert "Chebyshev" not in part
    pieces.append(part.split("\n", 1)[1].strip())
tail = (parts / "Final848.lean").read_text(encoding="utf-8")
pieces.append(tail[tail.index("namespace Erdos848Answer"):].strip())
data = ("\n\n".join(pieces) + "\n").encode()
guard = runpy.run_path(str(checkout / "tools/goldbach.py"))["local_check_proof"]
guard(data, {"imports": []}, checkout)
output = "CandidateMasked848.lean" if args.masked else "CandidatePrimeSum848.lean" if args.integer_theta else "Candidate848.lean"
(here / output).write_bytes(data)
print(json.dumps({"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest(),
                  "guard": "passed", "theorem": "Erdos848Desk.proposed_target"}))

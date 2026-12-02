"""Stage the rest of the middle branch at complete declaration boundaries for diagnosis."""
from pathlib import Path
import re


here = Path(__file__).resolve().parent
src = (here / "CandidatePrimeSum848.lean").read_text(encoding="utf-8")
body = src[src.index("namespace Middle848\n"):src.index("\nend Middle848\n")]
cuts = [
    ("MiddleResidues848", "private lemma exists_prime_sq_dvd"),
    ("MiddleQR848", "private def isQRBool"),
    ("MiddleEngine848", "private lemma diag_large_120_impl"),
    ("MiddleCasesA848", "private lemma nat_div_le_real ("),
    ("MiddleCasesB848", "private lemma vCount_odd_le"),
    ("MiddleCasesC848", "private lemma caseII_prime_split_le"),
]
positions = [body.index(start) for _, start in cuts] + [len(body)]
namespace = "OMA.P_Erdos848_R1_H2_R1_H1"
previous = None
for i, (name, _) in enumerate(cuts):
    imports = ["import " + previous] if previous is not None else []
    if i == 0:
        imports += ["import BasisBridge848"] + [
            line for line in src.split("\n\n", 1)[0].splitlines()
            if not any(x in line for x in ("Analysis.Complex.ExponentialBounds", "PrimesCongruentOne",
                                          "Analysis.SpecialFunctions.Log.Basic", "Combinatorics.Enumerative"))
        ]
    if i == len(cuts) - 1:
        imports.append("import MiddleCount848")
    chunk = body[positions[i]:positions[i + 1]]
    chunk = re.sub(r"(?m)^private (?=(?:theorem|lemma|def|structure|abbrev) )", "", chunk)
    start = "namespace Middle848\n\nopen scoped BigOperators Finset Nat.Prime\nnamespace " + namespace + "\nopen Finset\n"
    if i >= 2:
        start += "open scoped Classical\n"
    end = ("\nend " + namespace if i < len(cuts) - 1 else "") + "\nend Middle848\n"
    text = "\n".join(dict.fromkeys(imports)) + "\n\n" + start + "\n" + chunk.strip() + "\n" + end
    (here / (name + ".lean")).write_bytes(text.encode())
    previous = name

"""Generate an optional High4 sharing the actual verified High3 checkpoints."""
from pathlib import Path
import argparse
import re

from assemble_compact import CHECKOUT, HERE
import importlib.util


def once(text, old, new):
    if text.count(old) != 1:
        raise ValueError("Expected a unique source expression: " + old[:90])
    return text.replace(old, new)


def table(text, name):
    definition = re.search(rf"(?ms)^def {name} : List \(ℕ × PSt\) := \[.*?^\]", text)
    if not definition:
        raise ValueError("Missing exact checkpoint definition: " + name)
    rows = [tuple(map(int, r)) for r in re.findall(
        r"\((\d+), ⟨(\d+), (\d+), (\d+), (\d+)⟩\)", definition[0])]
    if not rows or len(rows) != definition[0].count("⟨"):
        raise ValueError("Unexpected checkpoint encoding")
    return definition[0], rows


def sublist_proof(smaller, larger):
    i = 0
    steps = []
    for row in larger:
        if i < len(smaller) and smaller[i] == row:
            i += 1
            steps.append("cons_cons")
        else:
            steps.append("cons")
    if i != len(smaller):
        raise ValueError("High4 is not a sublist of High3")
    term = "List.Sublist.slnil"
    for step in reversed(steps):
        term = f"List.Sublist.{step} _ ({term})"
    return term


def common(text):
    left = text.index("namespace ErdosComp\n\n")
    right = text.index("namespace ErdosComp\n\ndef PM ")
    return text[left:right]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--input", type=Path, default=HERE / "candidate")
    parser.add_argument("--out", type=Path, default=HERE / "shared-high")
    args = parser.parse_args()
    args.out.mkdir(exist_ok=True, parents=True)
    get = lambda f: (args.input / (f + ".lean")).read_text(encoding="utf-8")
    h3, h4 = get("High3848"), get("High4848")
    orig = h4
    common_src = common(h3)
    if common_src != common(h4):
        raise ValueError("High3 and High4 checker definitions differ.")
    names = re.findall(r"(?m)^(?:def|structure|inductive) ([A-Za-z0-9_]+)", common_src)
    aliases = "namespace ErdosComp\n\nexport High3848.ErdosComp (" + " ".join(names) + ")\n\nend ErdosComp\n\n"
    h4 = once(h4, common_src, aliases)
    for name in ("smallPrimes_filter", "PSH_eq"):
        statement = re.search(rf"(?m)^theorem {name} : .+? := by decide \+kernel$", h4)[0]
        assert statement in h3
        h4 = once(h4, statement, statement.replace("by decide +kernel", "High3848.Erdos848." + name))

    t3, large = table(h3, "tabH3")
    t4, small = table(h4, "tabH4")
    witness = sublist_proof(small, large)
    replacement = """theorem tabH4_sublist : List.Sublist tabH4 High3848.Erdos848.tabH3 :=
  WITNESS

theorem tabH4_valid : ∀ e ∈ tabH4, e.2 = stAt e.1 := by
  intro e he
  exact High3848.Erdos848.tabH3_valid e (tabH4_sublist.subset he)""".replace("WITNESS", witness)
    old = re.search(r"(?m)^set_option maxHeartbeats [0-9]+ in\nset_option maxRecDepth [0-9]+ in\n"
        r"theorem tabH4_ok [^\n]*\n\ntheorem tabH4_valid [^\n]*\n"
        r"  chainOK_sound tabH4 0 zeroSt rfl tabH4_ok", h4)[0]
    h4 = once(h4, old, replacement)
    original_body = orig[orig.index("namespace High4848\n"):].rstrip()
    new_body = h4[h4.index("namespace High4848\n"):].rstrip()
    text = once(get("Candidate848"), original_body, new_body)
    spec = importlib.util.spec_from_file_location("desk_guard", CHECKOUT / "tools/goldbach.py")
    guard = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(guard)
    guard.local_check_proof(text.encode(), {"imports": []}, CHECKOUT)
    if args.out.resolve() == args.input.resolve():
        raise ValueError("Use a separate output directory to retain the original.")
    (args.out / "High4848.lean").write_bytes(once(h4, "import Basis848", "import High3848").encode())
    (args.out / "Candidate848.lean").write_bytes(text.encode())
    # Test the original shared declarations, namespaces, numeric rows and proof term.
    # The High3 certificates are inputs, so this isolated test asserts only the transfer.
    test = 'import Init.Data.List.Sublist\n\nlocal notation "ℕ" => Nat\n\nnamespace High3848\n\n'
    test += common_src + "namespace Erdos848\nopen ErdosComp\n\n" + t3
    test += "\n\nend Erdos848\nend High3848\n\nnamespace High4848\n\n" + aliases
    test += "namespace Erdos848\nopen ErdosComp\n\n" + t4
    test += "\n\nexample : ErdosComp.stAt = High3848.ErdosComp.stAt := rfl\n"
    test += "\ntheorem transferPrimes\n"
    test += "    (hp : (List.range 4473).filter High3848.ErdosComp.isPrimeB = High3848.ErdosComp.smallPrimesL)\n"
    test += "    (hs : High3848.ErdosComp.PSH = High3848.ErdosComp.smallPrimesL.prod) :\n"
    test += "    (List.range 4473).filter isPrimeB = smallPrimesL ∧ PSH = smallPrimesL.prod := ⟨hp, hs⟩\n"
    test += "\ntheorem projection (h : ∀ e ∈ High3848.Erdos848.tabH3, e.2 = High3848.ErdosComp.stAt e.1) :\n"
    test += "    ∀ e ∈ tabH4, e.2 = stAt e.1 := by\n  have sub : List.Sublist tabH4 High3848.Erdos848.tabH3 :=\n    "
    test += witness + "\n  exact fun e he => h e (sub.subset he)\n\n#print axioms projection\n#print axioms transferPrimes\n"
    test += "\nend Erdos848\nend High4848\n"
    (args.out / "ProjectionOnly.lean").write_bytes(test.encode())
    print(f"{len(small)} of {len(large)} exact checkpoints; {len(text.encode())} bytes. Static guard passed.")


if __name__ == "__main__":
    main()

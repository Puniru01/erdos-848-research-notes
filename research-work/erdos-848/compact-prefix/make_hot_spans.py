"""Generate independent bounded kernel computations for the long residue classes."""
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
LIMIT = 5000000
WIDTH = 1024


def merge(names):
    if len(names) == 1:
        return names[0]
    half = len(names) // 2
    return f'(join_spans {merge(names[:half])} {merge(names[half:])})'


def main():
    witnesses = json.loads((HERE/'diagonal-5000000-100000-witnesses.json').read_text())
    pairs = [(p, r) for p,r in witnesses['small_p_and_root'] if 5 < p <= 137]
    lines = ['import CoverageRuntime', '', 'namespace Erdos848Coverage',
             '', 'set_option maxRecDepth 20000', 'set_option maxHeartbeats 0', '']
    for p,r in pairs:
        m = p*p
        count = LIMIT//m + 1
        for residue in (r, m-r):
            names = []
            for j in range(0, count, WIDTH):
                name = f'span_{p}_{residue}_{j//WIDTH}'
                size = min(WIDTH,count-j)
                lines += [f'private theorem {name} : span {m} {residue} {j} {size} = true := by decide +kernel']
                names.append(name)
            lines += [f'private theorem row_{p}_{residue} : span {m} {residue} 0 {count} = true :=',
                      '  '+merge(names), '']
        lines += [f'private theorem cert_{p} : checkPair 5000000 ordinaryMark ({p},{r}) = true := by',
                  f'  change (span {m} {r} 0 {count} && span {m} {m-r} 0 {count}) = true',
                  f'  rw [row_{p}_{r}, row_{p}_{m-r}]', '  rfl', '']
    lines += ['def hotPairs : List (Nat × Nat) := [' + ','.join(f'({p},{r})' for p,r in pairs)+']',
              '', 'theorem hot_pairs_checked : hotPairs.all (checkPair 5000000 ordinaryMark) = true := by',
              '  simp only [hotPairs, List.all_cons, List.all_nil, '+','.join(f'cert_{p}' for p,r in pairs)+', Bool.and_self]',
              '', 'end Erdos848Coverage']
    (HERE/'HotCertificate.lean').write_text('\n'.join(lines)+'\n',encoding='utf-8')


if __name__ == '__main__':
    main()

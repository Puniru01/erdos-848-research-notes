"""Compute integer periods and bounded Lean declarations for ordered mask verification."""
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent


def main():
    raw = json.loads((HERE/'diagonal-5000000-100000-witnesses.json').read_text())
    pairs = [(p,r) for p,r in raw['small_p_and_root'] if 5 < p <= 137]
    lines = ['import PeriodicResidues', 'import MaskRuntime848', 'import CoverageRuntime',
             '', 'namespace Erdos848Coverage.Dense', '', 'set_option maxRecDepth 20000', '']
    entries = []
    for p,r in pairs:
        m = p*p
        # At most three copies can be seen by a 250-wide window.
        bits = sum(1 << i for t in (r,m-r) for i in (t,t+m,t+2*m))
        lines += [f'private def bits{p} : Nat := {hex(bits)}', '']
        entries.append(f'({p},{r},bits{p})')
    lines += ['abbrev Entry := Nat × Nat × Nat',
              'def rows : List Entry := [' + ','.join(entries) + ']',
              'def roots : List (Nat × Nat) := rows.map (fun e => (e.1,e.2.1))', '',
              'def periodsValid (e : Entry) : Bool :=',
              '  let m := e.1*e.1',
              '  decide (125 ≤ m ∧ e.2.2 = (periodicRoot m e.2.1 ||| periodicRoot m (m-e.2.1)))',
              '',
              'theorem periods_valid : rows.all periodsValid = true := by decide +kernel', '',
              'def denseMask (base : Nat) : List Entry → Nat',
              '  | [] => 0',
              '  | e :: rest => (e.2.2 >>> ((base+1)%(e.1*e.1))) ||| denseMask base rest', '',
              'def ordinaryBits : Nat := ' + hex(sum(1<<i for i in range(250) if (i+1)%25 not in (7,18))),
              '',
              'def blockOK (j : Nat) : Bool :=',
              '  let required := denseMask (250*j) rows &&& ordinaryBits',
              '  let stored := Masked848.decodeMask (Masked848.packedAt j)',
              '  required &&& stored == required',
              '',
              'def denseSpan (start count : Nat) : Bool := allNat (fun j => blockOK (j+start)) count', '',
              'end Erdos848Coverage.Dense']
    (HERE/'DensePeriods.lean').write_text('\n'.join(lines)+'\n',encoding='utf-8')
    for name, groups in [('DenseTenth', 10), ('DenseRest', 90)]:
        start = 0 if name == 'DenseTenth' else 10
        defs = ['import DensePeriods', '', 'namespace Erdos848Coverage.Dense',
                '', 'set_option maxRecDepth 20000', 'set_option maxHeartbeats 0','']
        for g in range(start,start+groups):
            # Each certificate covers 200 contiguous blocks, i.e. 50,000 positions.
            defs += [f'theorem checkedGroup{g} : denseSpan {200*g} 200 = true := by decide +kernel']
        defs += ['', 'end Erdos848Coverage.Dense']
        (HERE/(name+'.lean')).write_text('\n'.join(defs)+'\n',encoding='utf-8')
    glue = ['import DenseTenth','import DenseRest','','namespace Erdos848Coverage.Dense','',
            'theorem checked_blocks {j : Nat} (hj : j < 20000) : blockOK j = true := by']
    def tree(a,b,indent):
        if b == a+1:
            return [indent+f'have h := allNat_ok (f := fun t => blockOK (t+{200*a})) checkedGroup{a} (j := j-{200*a}) (by omega)',
                    indent+f'simpa only [show j-{200*a}+{200*a}=j by omega] using h']
        c=(a+b)//2
        return ([indent+f'by_cases h{c} : j < {200*c}']+
                [indent+'· '+s[len(indent)+2:] if n==0 else s for n,s in enumerate(tree(a,c,indent+'  '))]+
                [indent+'· '+s[len(indent)+2:] if n==0 else s for n,s in enumerate(tree(c,b,indent+'  '))])
    glue += tree(0,100,'  ') + ['', 'end Erdos848Coverage.Dense']
    (HERE/'DenseBlocks.lean').write_text('\n'.join(glue)+'\n',encoding='utf-8')


if __name__ == '__main__':
    main()

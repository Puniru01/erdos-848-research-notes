"""Build bounded kernel checks for the original published small-prime table."""
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent


def main():
    roots = json.loads((HERE/'diagonal-5000000-100000-witnesses.json').read_text())['small_p_and_root']
    first = [(p,r) for p,r in roots if p<1005]
    lines = ['import DensePeriods','import SmallSieve848','','namespace Erdos848Coverage','',
             'set_option maxRecDepth 12000','set_option maxHeartbeats 0','',
             'private def table : { bs : List (List Nat) // SmallSieve848.smallRoots = SmallSieve848.rootsInBlocks 5 bs } :=',
             '  ⟨_,rfl⟩','',
             'private def cold (e : Nat × Nat) : Bool := Dense.roots.contains e || checkPair 5000000 ordinaryMark e','',
             'private def okBlocks : Nat → List (List Nat) → Prop',
             '  | _, [] => True',
             '  | s, cs::bs => (SmallSieve848.rowRoots s cs).all cold = true ∧ okBlocks (s+1000) bs','',
             'private theorem blocks_imply (s : Nat) (bs : List (List Nat)) (h : okBlocks s bs) :',
             '    (SmallSieve848.rootsInBlocks s bs).all cold = true := by',
             '  induction bs generalizing s with',
             '  | nil => rfl',
             '  | cons cs bs ih =>',
             '    obtain ⟨hh,ht⟩ := h',
             '    simp only [SmallSieve848.rootsInBlocks, List.all_append, hh, ih (s+1000) ht, Bool.and_self]','',
             'private def firstRoots : List (Nat × Nat) := ['+','.join(f'({p},{r})' for p,r in first)+']','',
             'private theorem first_eq : SmallSieve848.rowRoots 5 (table.1.getD 0 []) = firstRoots := by decide +kernel','']
    for p,r in first:
        lines += [f'private theorem point{p} : cold ({p},{r}) = true := by decide +kernel']
    lines += ['','private theorem c0 : (SmallSieve848.rowRoots 5 (table.1.getD 0 [])).all cold = true := by',
              '  rw [first_eq]', '  simp only [firstRoots, List.all_nil, List.all_cons, '+
              ','.join(f'point{p}' for p,r in first)+', Bool.and_self]','']
    for j in range(1,100):
        lines += [f'private theorem c{j} : (SmallSieve848.rowRoots {5+1000*j} (table.1.getD {j} [])).all cold = true := by decide +kernel']
    checks = [f'c{j}' for j in range(100)] + ['trivial']
    lines += ['','private theorem all_cold_blocks : okBlocks 5 table.1 :=',
              '  ⟨'+','.join(checks)+'⟩','',
              'theorem checked_cold :',
              '    SmallSieve848.smallRoots.all (fun t => Dense.roots.contains t || checkPair 5000000 ordinaryMark t) = true := by',
              '  rw [table.2]', '  exact blocks_imply 5 table.1 all_cold_blocks', '',
              'end Erdos848Coverage']
    (HERE/'ColdCheck.lean').write_text('\n'.join(lines)+'\n',encoding='utf-8')


if __name__ == '__main__':
    main()

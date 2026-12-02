# Erdős 848 proof sources and the optional shared High4

The six proofs and three reductions in `compact-upstream` come from [Left to Solve at commit fafcc65](https://github.com/lefttosolve2/open-math-agents/tree/fafcc65e3c617d3fb267f3ccb68e9efdf6c6c1d9). The assembler compares the Git blob ID of each original file with `compact-upstream/blobs.json` before using it. The directory includes the original `LICENSE` and `NOTICE`. The notice names Guillaume Baud and the Left to Solve contributors as copyright holders and applies Apache-2.0 to the Lean proofs and reductions.

The top reduction adapts Alex Chengyu Li’s finite coloring argument. The sieve proofs credit MacchaCat’s formalization, Deldor14’s unitary-divisor sieve, and the contributors named in the pinned files. Left to Solve’s merged work includes [the top reduction by marcusbuffett](https://github.com/lefttosolve2/open-math-agents/pull/4512), [the small range by zzzfu411](https://github.com/lefttosolve2/open-math-agents/pull/84215), [the middle range by minimumnz](https://github.com/lefttosolve2/open-math-agents/pull/65209), [High1 by wtho704](https://github.com/lefttosolve2/open-math-agents/pull/19045), and [High2 by marcusbuffett](https://github.com/lefttosolve2/open-math-agents/pull/6290). The two final analytic cases have [High3](https://github.com/lefttosolve2/open-math-agents/pull/22172) and [High4](https://github.com/lefttosolve2/open-math-agents/pull/22182) contributions by mattdorman and [High3](https://github.com/lefttosolve2/open-math-agents/pull/64691) and [High4](https://github.com/lefttosolve2/open-math-agents/pull/64710) revisions by wezn.

## High3 and High4 checkpoint transfer

The PR sources each define the same prime table below 4,473, its primorial, the same four-field `PSt` type, and the same checkpoint verifier. Every High4 pair `(index, state)` occurs identically and in the same order in High3. High3 has one additional pair at index 1,500. The remaining indices are 31, 41, 764, 1,000, 2,000, 2,500, 3,804, 5,000, and 15,000.

`share_high_tables.py` checks the shared definitions byte for byte and all five coordinates per row, then generates the list inclusion as a Lean proof term. High4 imports High3’s definitions, its two prime-table equality proofs, and its `tabH3_valid` theorem. Its analytic estimates and final rows still use the original High4 source. There is no change to the independent High3 certificate run.

From this directory, the following builds the comparison version with the three available high-range source overrides, then builds the shared version.

```sh
python assemble_compact.py --overrides ../short-bound/overrides --out ported-components
python share_high_tables.py --input ported-components --out shared-high
lean -j1 shared-high/ProjectionOnly.lean
```

The local test with Lean 4.36.0 checked both `High4848.Erdos848.projection` and `High4848.Erdos848.transferPrimes` and printed an empty axiom set for each. This test uses the actual checker definitions and both checkpoint tables. It takes the High3 validity and prime certificates as hypotheses. The file `shared-high/Candidate848.lean` passed the official lexical guard. Acceptance of the full combined mathematical proof requires separate replay of every branch in the desk environment.

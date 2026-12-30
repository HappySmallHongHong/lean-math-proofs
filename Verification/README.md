# Current strict verification / 新编号实际核验

- Pinned Lean 4.19.0, commit 6caaee842e94; Mathlib c44e0c8ee63ca166450922a373c7409c5d26b00b.
- All 60 new numbered main modules plus separate C0064 freshly compiled strict on x86_64 Linux with 1 MiB stack, actual .olean/.ilean/.c and untouched named axiom reports; separately macOS single-worker 1 MiB strict replay and actual aggregate against verified exact inherited object hashes.
- 1,770 earlier source/log rows and prior objects exact; actual prior hosted main 179e7a0e run 52663743884 job162978160882 SUCCESS and all 4,617 named reports matched exact multiset. Prior sources were not freshly recompiled in current local replay. Six historical valid duplicate/nonqualifying records retained. Current hosted verification separate.
- [Per-file hashes and axiom reports](MANIFEST.csv), [summary](SUMMARY.json), [aggregate output](aggregate.log).
- Totals: 1831 distinct source files, 4829 named reports, 4358 standard-only, 471 axiom-free. Only propext, Classical.choice and Quot.sound or subset; zero warning/error/sorryAx/Lean.ofReduceBool.

| Scope | Files | Reports | Standard-only | Axiom-free |
|---|---:|---:|---:|---:|
| main | 1766 | 4549 | 4088 | 461 |
| correction | 64 | 279 | 269 | 10 |
| quality | 1 | 1 | 1 | 0 |

Main qualifying count excludes duplicate records, correction and quality companions. Prior raw source/log bytes unchanged.

## Previous portability correction

Hosted run 52486093622 previously hit N1526 stack overflow. Corrected actual portable proof and full hosted rerun 52492589255 SUCCESS; [historical record](../Evidence/Records/R0314.md). All current Linux new proofs actually constrained to 1 MiB stack.

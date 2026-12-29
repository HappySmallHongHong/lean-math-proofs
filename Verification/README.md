# Current strict verification / 新编号实际核验

- Exact Lean: Lean (version 4.19.0, arm64-apple-darwin23.6.0, commit 6caaee842e94, Release); Mathlib commit c44e0c8ee63ca166450922a373c7409c5d26b00b.
- The previous numeric migration actually freshly compiled 1,585 source files. Their exact source, raw-log and olean hashes were verified unchanged here, not recompiled a second time.
- All 60 new numbered modules were freshly compiled with lean --root=repository -DwarningAsError=true -j1 -o isolated-module.olean source. The full aggregate LeanMathProofs.lean was freshly compiled against the exact old and new oleans, exit 0. Hosted CI is a separate acceptance gate.
- [Per-file hashes and axiom reports](MANIFEST.csv), [summary](SUMMARY.json), [aggregate output](aggregate.log). Raw logs unedited.
- Totals: 1645 distinct files checked across these verified runs; 4276 named reports, 3849 standard-only, 427 axiom-free. Only propext, Classical.choice, and Quot.sound (or a subset) permitted, no warning/error/sorryAx/Lean.ofReduceBool.

| Scope | Files | Reports | Standard-only | Axiom-free |
|---|---:|---:|---:|---:|
| main | 1582 | 4010 | 3593 | 417 |
| correction | 62 | 265 | 255 | 10 |
| quality | 1 | 1 | 1 | 0 |

The main proof count excludes correction and quality companions. Old raw source/log files are immutable.

## Portability correction

Previous hosted run 52486093622 encountered a stack overflow in N1526. The corrected proof preserves the source and both theorem statements, avoids large kernel list reduction, and was freshly verified on pinned Lean with direct and 1 MiB stack/C-output checks. Full aggregate freshly succeeds locally; hosted rerun remains separate. [Correction record](../Evidence/Records/R0314.md).

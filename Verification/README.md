# Current strict verification / 新编号实际核验

- Pinned Lean 4.19.0, commit 6caaee842e94; Mathlib c44e0c8ee63ca166450922a373c7409c5d26b00b.
- All 60 new numbered main modules and one separate correction companion C0063 freshly compiled on x86_64 Linux using 1 MiB stack, warning-as-error, actual .olean/.ilean/.c output; unedited direct raw logs retained. The same 61 sources freshly recompiled on arm64 Mac with one worker, ordinary Bash 1 MiB stack, strict warning-as-error and actual .olean output; all named reports matched Linux. Actual full main aggregate succeeded.
- Prior 1705 source/log rows were checked byte-exact to previously accepted main de24dd5c, hosted run 52506021790 SUCCESS. Of these, 1645 inherited historical object SHA-256 matched, and 60 earlier actual Mac strict exit/named-log receipts matched, with their current object hash newly recorded. The old1705 were not freshly recompiled as part of this local run. Hosted CI for this candidate remains a separate gate.
- [Exact per-file hashes and axiom reports](MANIFEST.csv), [summary](SUMMARY.json), [aggregate output](aggregate.log).
- Totals: 1766 distinct source files, 4594 named reports, 4156 standard-only and 438 axiom-free. Only propext, Classical.choice and Quot.sound or subset; zero warning/error/sorryAx/Lean.ofReduceBool.

| Scope | Files | Reports | Standard-only | Axiom-free |
|---|---:|---:|---:|---:|
| main | 1702 | 4322 | 3894 | 428 |
| correction | 63 | 271 | 261 | 10 |
| quality | 1 | 1 | 1 | 0 |

Main proof count excludes corrections and quality companions. Prior raw source/log bytes unchanged.

## Previous portability correction

Hosted run 52486093622 previously hit N1526 stack overflow. Corrected actual portable proof and full hosted rerun 52492589255 SUCCESS; [historical record](../Evidence/Records/R0314.md). New proofs all use 1 MiB bounded-stack preflight.

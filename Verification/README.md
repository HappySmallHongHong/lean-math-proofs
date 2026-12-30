# Current strict verification / 新编号实际核验

- Pinned Lean 4.19.0, commit 6caaee842e94; Mathlib c44e0c8ee63ca166450922a373c7409c5d26b00b.
- All 61 new numbered main modules plus separate C0065 and C0066 freshly compiled strict on x86_64 Linux with 1 MiB stack, actual .olean/.ilean/.c and untouched named axiom reports; separately macOS single-worker 1 MiB strict replay and actual aggregate against verified exact inherited object hashes.
- 1,831 earlier source/log rows and prior objects exact; actual prior hosted main 8686f7263 run 52676877559 job163021222433 SUCCESS and all 4,829 named reports matched exact multiset. Prior sources were not freshly recompiled in current local replay. Seven historical valid duplicate/nonqualifying records retained, including [N0061 retrospective](../Evidence/Records/R0334.md). Current hosted verification separate.
- [Per-file hashes and axiom reports](MANIFEST.csv), [summary](SUMMARY.json), [aggregate output](aggregate.log).
- Totals: 1894 distinct source files, 5064 named reports, 4567 standard-only, 497 axiom-free. Only propext, Classical.choice and Quot.sound or subset; zero warning/error/sorryAx/Lean.ofReduceBool.

| Scope | Files | Reports | Standard-only | Axiom-free |
|---|---:|---:|---:|---:|
| main | 1827 | 4776 | 4291 | 485 |
| correction | 66 | 287 | 275 | 12 |
| quality | 1 | 1 | 1 | 0 |

Main qualifying count excludes duplicate records, correction and quality companions. Prior raw source/log bytes unchanged.

## Previous portability correction

Hosted run 52486093622 previously hit N1526 stack overflow. Corrected actual portable proof and full hosted rerun 52492589255 SUCCESS; [historical record](../Evidence/Records/R0314.md). All current Linux new proofs actually constrained to 1 MiB stack.

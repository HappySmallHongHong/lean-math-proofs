# Current strict verification / 新编号实际核验

- Pinned Lean 4.19.0, commit 6caaee842e94; Mathlib c44e0c8ee63ca166450922a373c7409c5d26b00b.
- All 60 new numbered modules were freshly compiled in x86_64 Linux with 1 MiB stack, strict warning-as-error and actual .olean/.ilean/.c output; raw logs preserved unedited. Independently fresh macOS strict compilation of the same new sources and actual full aggregate against verified exact inherited old Mac .oleans succeeded.
- 1,645 inherited source/log rows are byte-exact to the earlier accepted main fbec0bbb, hosted run 52492589255 SUCCESS, not recompiled in full locally. Hosted CI for this candidate is a separate gate.
- [Per-file hashes and axiom reports](MANIFEST.csv), [summary](SUMMARY.json), [aggregate output](aggregate.log).
- Totals: 1705 distinct checked source files, 4420 named reports, 3987 standard-only, 433 axiom-free. Only propext, Classical.choice and Quot.sound or subset; zero warning/error/sorryAx/Lean.ofReduceBool.

| Scope | Files | Reports | Standard-only | Axiom-free |
|---|---:|---:|---:|---:|
| main | 1642 | 4154 | 3731 | 423 |
| correction | 62 | 265 | 255 | 10 |
| quality | 1 | 1 | 1 | 0 |

Main proof count excludes correction and quality companions. Prior raw source/log bytes unchanged.

## Previous portability correction

Hosted run 52486093622 previously hit N1526 stack overflow. Corrected actual portable proof and full hosted rerun 52492589255 SUCCESS; [historical record](../Evidence/Records/R0314.md). Current new Linux all use bounded stack preflight.

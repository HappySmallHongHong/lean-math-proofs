# Current strict verification / 新编号实际核验

- Pinned Lean 4.19.0 commit 6caaee842e94; Mathlib c44e0c8ee63ca166450922a373c7409c5d26b00b.
- Four new source-specific replacements N1703–N1706 freshly compiled on x86_64 Linux using 1 MiB stack, strict warning-as-error, actual .olean/.ilean/.c outputs; raw logs retained. All four independently replayed in arm64 Mac ordinary Bash 1 MiB stack single worker, strict warning-as-error and actual .olean; all named reports matched Linux and actual full aggregate succeeded.
- Prior 1,766 source/log rows and previously recorded object SHA-256 all checked exact against prior local actual receipts and hosted accepted main f9611660 run 52521763684 job 162492697221. Prior 4,594 raw named axiom reports matched exact multiset; source/log bytes unchanged. Old sources were not freshly recompiled in this local corrective replay.
- The [retrospective direct-overlap audit](../Evidence/Records/R0323.md) revises the preceding actual qualifying count to 1,696 without invalidating any proof; four distinct replacements restore 1,700 qualifying among 1,706 checked main modules only after the current separate hosted CI gate. Six checked historical excluded records remain valid, retained and uncounted.
- [Exact per-file hashes and axiom reports](MANIFEST.csv), [summary](SUMMARY.json), [aggregate output](aggregate.log).
- Totals: 1,770 distinct source files, 4,617 named reports, 4,179 standard-only and 438 axiom-free. Only propext, Classical.choice and Quot.sound or subset; zero warnings/errors/sorryAx/Lean.ofReduceBool.

| Scope | Files | Reports | Standard-only | Axiom-free |
|---|---:|---:|---:|---:|
| main | 1706 | 4345 | 3917 | 428 |
| correction | 63 | 271 | 261 | 10 |
| quality | 1 | 1 | 1 | 0 |

All checked counts include valid excluded historical source proofs, but qualifying count excludes both duplicate records and correction/quality companions.

## Previous portability correction

Hosted run 52486093622 previously hit N1526 stack overflow. Corrected actual portable proof and full hosted rerun 52492589255 SUCCESS; [historical record](../Evidence/Records/R0314.md). All new source checks use 1 MiB bounded stack.

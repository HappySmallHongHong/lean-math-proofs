# Current fresh strict verification / 新编号实际核验

- Exact Lean: Lean (version 4.19.0, arm64-apple-darwin23.6.0, commit 6caaee842e94, Release); Mathlib commit c44e0c8ee63ca166450922a373c7409c5d26b00b.
- Fresh per-file compiler invocation: lean --root=repository -DwarningAsError=true -j1 -o isolated-module.olean source. Dependencies were built in topological order into a fresh isolated output tree using the pinned Mathlib cache.
- Every numbered source was actually checked; exit 0. The full aggregate LeanMathProofs.lean was then freshly compiled against these exact numbered oleans, exit 0. This is the actual direct Lean check, not a claim that the hosted GitHub workflow already ran.
- Exact, unedited compiler logs in this directory; [per-file hashes and axiom reports](MANIFEST.csv), [summary](SUMMARY.json), [aggregate output](aggregate.log).
- Totals: 1585 distinct files checked; 4137 actual named reports, 3714 standard-only and 423 axiom-free. Only propext, Classical.choice, and Quot.sound (or a subset) were permitted; no sorryAx, Lean.ofReduceBool, warning or error in checked logs.

| Scope | Files | Reports | Standard-only | Axiom-free |
|---|---:|---:|---:|---:|
| main | 1522 | 3871 | 3458 | 413 |
| correction | 62 | 265 | 255 | 10 |
| quality | 1 | 1 | 1 | 0 |

Main proof count excludes the correction and quality companions. Original pre-renumber compiler logs remain immutable in a private archival package; no historical raw output was modified or substituted.

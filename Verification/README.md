# Current strict verification / 新编号实际核验

- Pinned Lean 4.19.0, commit 6caaee842e94; Mathlib c44e0c8ee63ca166450922a373c7409c5d26b00b.
- All 69 new numbered main modules plus separate C0067/C0068 freshly compiled strict on x86_64 Linux with 1 MiB stack, actual .olean/.ilean/.c. Exact independent fresh subset replay also passed. All 1894 historical source/log rows preserved.
- Actual full Linux verification: 1934 freshly compiled, 31 exact recorded Linux source/log/object triples reused; actual complete aggregate exit0, 1965 source/log entries. Raw named axiom audit matches exact historical and new evidence. Mac first20 new modules replayed and 1894 prior object/source/log hashes matched, then safety stop due host load; no full Mac aggregate claimed. Hosted GitHub verification remains separate.

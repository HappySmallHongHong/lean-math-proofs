# Prior-public Lean statement screening (2026-12-26)

This bounded check was performed independently on ten official Euclid subproblems before inclusion. No precise prior Lean statement or proof was identified by these searches. This is not evidence of a worldwide first; equivalent reformulations or unindexed works may evade these fingerprints. Related mathematical lemmas and conventional methods already exist.

Local sources and pinned revisions:
- User repository: compared 81 existing source files and all file names, not overlapping.
- [Mathlib](https://github.com/leanprover-community/mathlib4/tree/c44e0c8ee63ca166450922a373c7409c5d26b00b), v4.19.0, 6305 Mathlib Lean files.
- [miniF2F](https://github.com/google-deepmind/miniF2F/tree/f0a20e14c1eeccd859d51bb4c2b3ee487889c303), about 501 theorem blocks (504 split blocks including preambles).
- [ProofNet](https://github.com/zhangir-azerbayev/ProofNet/tree/509ad79710ed4f46ff5c282ed5640c1aa9ac3f30), all 24 JSONL files, including benchmark and generated/duplicate auxiliary records. 99,884 individual rows were screened; benchmark proper contains 371 validation/test statements.
- [Lean Workbook canonical JSON](https://huggingface.co/datasets/internlm/Lean-Workbook/blob/4db66c03298bb5a20b5b1e1923d8f42051a4851f/lean_workbook.json), full 140,214 entries; natural language, Lean theorem and answer fields, SHA256 577430f83caf094f1d9b99c9a3d18d92130fa21e74939d1b528b39c1927a7b0c.
- [Compfiles](https://github.com/dwrensha/compfiles/tree/3bea83daec5469bae39cb4db5e2b2143347548c2), all 653 contest files.
- Public GitHub-indexed web search using the following distinct problem-specific phrases. No exact result returned.

| Contest module | Indexed query preceded by site:github.com |
|---|---|
| Euclid2018Q8b | Euclid 2018 rectangle 718 250 Lean |
| Euclid2019Q6b | Euclid 2019 trapezoid geometric sequence perpendicular Lean |
| Euclid2019Q10c | Euclid 2019 Serge Lis S(7) Lean |
| Euclid2023Q5b | Euclid 2023 triangle 21 4/5 Lean |
| Euclid2023Q6a | Euclid 2023 770 shaded triangle Lean |
| Euclid2023Q7a | Euclid 2023 Akshan red marbles Lean |
| Euclid2025Q5a | Euclid 2025 lock 20 30 Lean |
| Euclid2025Q6a | Euclid 2025 twelve points isosceles Lean |
| Euclid2024Q9b | Euclid 2024 ant changes direction nine Lean |
| Euclid2021Q7a | Euclid 2021 Victor red green balls Lean |

The corpus search `screen.py` implements normalized case/whitespace-independent distinctive conjunctions for each problem; exact predicates and match counts are recorded in `novelty_scan_raw.txt`. The initial scan found broad multi-record co-occurrences in miniF2F/ProofNet; refinement to individual records removed these false positives. Compfiles loose matches for twelve circle points were IMO 1959 P6, 1978 P4, 1982 P2 and 2023 P6 (different constructions or triangle properties). Compfiles loose matches for ant problem were USA 2014 P4 (hexagonal grid game) and USA 2024 P2 (set intersection counting) — different topics/parameters. Six initial Mathlib ant-word co-occurrences were ordinary words containing the substring "ant" in Turing machines and unrelated analysis; no exact contest result. Public search results included Euclid's historical geometry formalizations and an unrelated twelve-point Ramsey result, none the same problem.

The audit is not a semantic-equivalence search across every possible Lean encoding; it cannot establish universal nonexistence. Use public wording "No exact prior public Lean statement was located in the documented bounded search as of 2026-12-26." No claims of mathematical originality or worldwide first formalization.

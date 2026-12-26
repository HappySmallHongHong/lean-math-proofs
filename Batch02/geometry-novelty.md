# Bounded prior formalization screening (2026-12-26)

No exact existing Lean formalization was located by the following bounded tests. This is not a proof of global absence, priority, or originality of the mathematics.

## Public web and GitHub index searches

Queries were run through the public web index and reviewed for matching Lean sources. Search results included ordinary CEMC problems/solutions, unrelated geometry articles, and unrelated repositories, or were empty. No exact checked Lean proof was found. GitHub-index queries used these exact strings:

- site:github.com "2024 Euclid" "triangle ACD" Lean
- site:github.com "2024 Euclid" "balancing pair" Lean
- site:github.com "2025 Euclid" "rectangle" "CF" Lean
- site:github.com "2025 Euclid" "672" Lean
- site:github.com "2026 Euclid" "P(10,0)" Lean
- site:github.com "2023 Euclid" "square lattice" Lean
- site:github.com "2022 Euclid" "PQRS" Lean
- site:github.com "2022 Euclid" "ACD" Lean
- site:github.com "2022 Euclid" "72/5" "Lean"
- site:github.com "2021 Euclid" "V(1,18)" Lean

Broader searches included the corresponding year and distinctive statement phrase with Lean, GitHub, Mathlib, miniF2F, ProofNet, or Lean Workbook. For the dataset queries, the canonical corpus was retrieved directly instead of relying only on web results.

## Direct corpus inspection

- Mathlib v4.19.0, https://github.com/leanprover-community/mathlib4/tree/c44e0c8ee63ca166450922a373c7409c5d26b00b. Searched actual source files using `rg -ni 'Euclid202[1-6]|balancing pair|CEMC|University of Waterloo' Mathlib --glob '*.lean'`; no hits.
- https://github.com/google-deepmind/miniF2F at commit f0a20e14c1eeccd859d51bb4c2b3ee487889c303 — examined both Valid and Test Lean files (501 theorem blocks from a declaration regex). Case-insensitive source-name and fingerprint scan returned zero for every selected target.
- https://github.com/zhangir-azerbayev/ProofNet at commit 509ad79710ed4f46ff5c282ed5640c1aa9ac3f30 — examined 371 test/validation JSONL rows. Same scan yielded no exact matching target.
- https://huggingface.co/datasets/internlm/Lean-Workbook — downloaded the **full canonical JSON** at https://huggingface.co/datasets/internlm/Lean-Workbook/resolve/4db66c03298bb5a20b5b1e1923d8f42051a4851f/lean_workbook.json. 140,214 records (57,321 workbook and 82,893 plus); SHA-256 `577430f83caf094f1d9b99c9a3d18d92130fa21e74939d1b528b39c1927a7b0c`. All 10 specific fingerprint queries on statement, answer and formal-statement fields returned zero, and CEMC, University of Waterloo, Euclid Contest and balancing pair source identifiers in natural-language statements returned zero.
- Separately scanned the public indexed parquet export (25,214 rows / 13,517 distinct IDs; SHA-256 `80275c48d2ec0f989aadb248380f37b9da5131c48a17a7a92898f760c2c663f2`), which is only a partial tactic-state snapshot. It gave no exact match; five number-only hits for Q2025Q6b were unrelated algebra statements. Some dataset-server BM25 requests had 503/timeouts; direct full JSON eliminated reliance on those calls.

### Fingerprints used on the full canonical Lean-Workbook JSON

Word boundaries, case insensitive; all terms in each list required in one record (joined natural-language statement, answer, formal statement).

| Target | Terms | Exact lexical hits |
|---|---|---:|
| 2024Q4b | triangle, ACD, ABO | 0 |
| 2024Q10b | balancing, pair | 0 |
| 2025Q4b | rectangle, 24, 18, 6, CF | 0 |
| 2025Q6b | quadrilateral, 56, 33, 39, 52 | 0 |
| 2026Q3c | parabola, 10, 7, 195 | 0 |
| 2023Q6b | square, lattice, 16 | 0 |
| 2022Q4b | PQRS, perimeter, 8, x | 0 |
| 2022Q7b | ACD, cos, 3, 5, 4 | 0 |
| 2022Q8a | parabola, 72, 5, 4a | 0 |
| 2021Q3c | parabola, 18, 48 | 0 |

For miniF2F and ProofNet a separate token set used 2024Q4b [18,5,13,3,6]; 2024Q10b [2,4,balancing]; 2025Q4b [24,18,6,15]; 2025Q6b [56,33,39,52,672,13]; 2026Q3c [10,7,30,195]; 2023Q6b [square,lattice,16]; 2022Q4b [22,46,8,9,perimeter]; 2022Q7b [cos,13,7,15,20]; 2022Q8a [72,5,parabola,area]; 2021Q3c [18,16,48,parabola]. All returned zero.

These checks are lexical rather than mathematical equivalence search: alternate encodings, renamings, translations, later public publications, unindexed, or private files may escape the checks. The whole dataset files are examination inputs and are not redistributed in this project.

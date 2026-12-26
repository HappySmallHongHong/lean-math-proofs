# Batch07 bounded novelty audit (2026-12-26)

No exact prior public Lean statement was identified by the specified searches. Exact prior public wanted/unfinished Lean statements are disqualifying just as complete earlier proofs. This bounded review is not a global first-proof claim.

- Exact prior baseline: commit 7da710f, 322 Lean files; fingerprints yielded zero matches. Checked all available prior staging: Batch06 has 68 files and zero hits. Earlier staging directories were reset (0 records) and not claimed searched; existing prior-exclusion documentation (`Batch02/excluded.md` and `Batch03..06/axiom-excluded.md`) and all repo markdown were searched for CIMC or Canadian Intermediate, zero hits. All ten are distinct contest source identifiers from this body of work.
- [Mathlib v4.19.0](https://github.com/leanprover-community/mathlib4/tree/c44e0c8ee63ca166450922a373c7409c5d26b00b), 6305 files.
- [Lean Workbook + Plus](https://huggingface.co/datasets/internlm/Lean-Workbook/blob/4db66c03298bb5a20b5b1e1923d8f42051a4851f/lean_workbook.json), entire canonical 140214 records, SHA256 577430f83caf094f1d9b99c9a3d18d92130fa21e74939d1b528b39c1927a7b0c, searched informal statements, Lean statements and answers.
- [miniF2F Lean4](https://github.com/yangky11/miniF2F-lean4) commit 5746b7d, 980 theorem blocks; [ProofNet](https://github.com/zhangir-azerbayev/ProofNet/tree/509ad79710ed4f46ff5c282ed5640c1aa9ac3f30), 99884 individual JSONL records including duplicates/auxiliary outputs; [Compfiles](https://github.com/dwrensha/compfiles/tree/3bea83daec5469bae39cb4db5e2b2143347548c2), 653 contest files. All final mathematical fingerprints produced zero hits, with exact rules and counts in [geometry-screen.py](geometry-screen.py) and [geometry-screen-counts.txt](geometry-screen-counts.txt).

Public web-index queries were issued once across each of GitHub, [Trough](https://trough.jackmccarthy.org/roadmap/atlas/), [ATLAS](https://github.com/facebookresearch/atlas-lean), [Pith](https://pith.science/) and [Google Formal Papers](https://github.com/google-deepmind/formal-papers), using the domains site:github.com, site:trough.jackmccarthy.org, site:github.com/facebookresearch/atlas-lean, site:pith.science, site:github.com/google-deepmind/formal-papers. Queries:

| Module | Exact public query phrase |
|---|---|
| CIMC2021B2c | CIMC 2021 circles tangent 25 16 radius r Lean |
| CIMC2022B2c | CIMC 2022 lines 2m x y 4m 7n 4y 28n area 2022 Lean |
| CIMC2022B3c | CIMC 2022 Beatrice Hieu 13/200 scooter Lean |
| CIMC2023B2d | CIMC 2023 RD sum four-digit 1001 110 Lean |
| CIMC2024A5 | CIMC 2024 Lakshmi table 95 rows 7 columns 5 Lean |
| CIMC2024A6 | CIMC 2024 diameters eight points multiple 3 2 probability Lean |
| CIMC2024B1c | CIMC 2024 quadrilateral P 28 4 Q c c R 25 c+2 area 180 Lean |
| CIMC2024B2d | CIMC 2024 Errol endurance 5 hours 12 8 4 integer triples Lean |
| CIMC2025A6 | CIMC 2025 floor 2x 3x 5x 7x 2025 Lean |
| CIMC2025B2d | CIMC 2025 Blaise list exactly 10 integers consecutive 2s Lean |

Returned web results were unrelated modeling resources, generic repositories, general circle geometry, Erdős problems, digit measures, and unrelated papers rather than the exact contest statements. These checks target indexed public declarations (including wanted); no complete local clone of ATLAS, Pith, or Formal Papers is claimed. The mathematical derivations use standard prior lemmas, and equivalent reformulations or unindexed code can evade such searches. Public wording should be “No exact prior public Lean statement located in the stated bounded search as of 2026-12-26.”

The public script takes directories for the pinned public corpus, Mathlib repository and historical main repository as arguments; prepare the corpus directory with lean_workbook.json, miniF2F, ProofNet and compfiles checkouts. Counts of optional historical working copies are reported only as supplemental screening metadata, not redistributed.

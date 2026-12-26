# Prior-public-formalization screening (2026-12-26)

The ten source identifiers are distinct from all 141 preexisting published modules in the Batch04 checkout (the committed pre-Batch04 version; current staged Batch04 copies are deliberately excluded from the previous-file scan). No exact prior Lean statement was located by the bounded search, including publicly indexed wanted declarations. This does not establish that no public or private proof exists or a worldwide first.

Corpora searched: [Mathlib](https://github.com/leanprover-community/mathlib4/tree/c44e0c8ee63ca166450922a373c7409c5d26b00b) v4.19.0, [miniF2F](https://github.com/google-deepmind/miniF2F/tree/f0a20e14c1eeccd859d51bb4c2b3ee487889c303), [ProofNet](https://github.com/zhangir-azerbayev/ProofNet/tree/509ad79710ed4f46ff5c282ed5640c1aa9ac3f30), full [Lean Workbook canonical JSON](https://huggingface.co/datasets/internlm/Lean-Workbook/blob/4db66c03298bb5a20b5b1e1923d8f42051a4851f/lean_workbook.json) (140,214 entries, SHA256 577430f83caf094f1d9b99c9a3d18d92130fa21e74939d1b528b39c1927a7b0c), [Compfiles](https://github.com/dwrensha/compfiles/tree/3bea83daec5469bae39cb4db5e2b2143347548c2), old 81-module checkout and Batch03 staging, and the committed 141-module checkout. Corpus search uses mathematical conjunctions and distinctive names, lowercases/removes whitespace. `screen.py` and `novelty_scan_raw.txt` record exact rules and refined counts. Initial broad hits for 2015 Q5(a) were unrelated triangle inequalities, category-theory triangle identities, and different contest questions caused by numeric substring hits; after refining to distinctive coordinate constraints, there were no matches. All other nine had zero hits even in the initial scan.

Public web search of GitHub-indexed code plus targeted Trough/ATLAS queries (including wanted declarations) for all ten source problems. No exact statement returned; results included general Euclidean geometry proofs, unrelated permutations, and broad generic topics. Trough and live ATLAS screens are limited to public web indexing, not a full local mirror.

| Module | GitHub query (prefixed with site:github.com) | Trough/ATLAS key terms (prefixed with site:trough.jackmccarthy.org or site:github.com/facebookresearch/atlas-lean) |
|---|---|---|
| Euclid2015Q5a | Euclid 2015 triangle DE DB9 EC8 Lean | 2015 Euclid DB EC triangle; DB EC DE 29 triangle |
| Euclid2015Q8a | Euclid 2015 parabola circle k triangle integer area Lean | 2015 Euclid parabola circle integer area; parabola circle three integer area |
| Euclid2015Q8b | Euclid 2015 isosceles inscribed two circles ratio Lean | isosceles larger circle smaller circle |
| Euclid2016Q6b | Euclid 2016 right triangle side 60 arithmetic sequence Lean | arithmetic sequence right triangle 60 |
| Euclid2016Q8a | Euclid 2016 parallelogram AE20 AF32 cos Lean | parallelogram AE AF 32 |
| Euclid2016Q9a | Euclid 2016 string ABBA ten letters Lean | ABBA strings ten |
| Euclid2016Q9b | Euclid 2016 square EDF 45 x y z Lean | square EDF 45 |
| Euclid2017Q5b | Euclid 2017 points 1 2 11 2 k 6 triangle Lean | right triangle 1,2 11,2 |
| Euclid2017Q9a | Euclid 2017 permutations average absolute differences 1 2 3 4 Lean | permutations average absolute a_1 a_4 |
| Euclid2018Q7a | Euclid 2018 canoe triplets Barry Carrie Mary Lean | canoes triplets |

[ATLAS roadmap](https://trough.jackmccarthy.org/roadmap/atlas/) maps the public wanted statements as well as proved results; related generic triangle geometry is present, but no matching problem-specific result was located. Ordinary Lean lemmas underlying these proofs are not novel; this screen considers exact contest statements and excludes any exact public statement even if it is unproved. Search fingerprints and indexing cannot enumerate all mathematical reformulations, all source libraries, or private work. Public language should be "no exact prior public Lean statement was located in the specified bounded search as of 2026-12-26".

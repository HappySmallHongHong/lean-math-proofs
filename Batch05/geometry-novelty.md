# Fifth-tranche bounded novelty screening (2026-12-26)

No exact prior public Lean statement was found among the checked sources. Public statements with proof holes or wanted declarations are disqualifying if mathematically exact, but no such match was identified. This is a bounded search, not a global first-proof or novel-mathematics claim.

Pinned prior checkout: `2169fc5`, 202 Lean modules (excluding newly staged Batch05). Screened all 202 source files and all prior staged Batch02 (72), Batch03 (78), Batch04 (68) files, including excluded candidates. Source identifiers and distinctive mathematical fingerprints yielded zero matches in all old files.

Public corpora:
- [Mathlib v4.19.0](https://github.com/leanprover-community/mathlib4/tree/c44e0c8ee63ca166450922a373c7409c5d26b00b) (6305 files).
- [InternLM Lean Workbook/Plus full canonical JSON](https://huggingface.co/datasets/internlm/Lean-Workbook/blob/4db66c03298bb5a20b5b1e1923d8f42051a4851f/lean_workbook.json) (140214 entries, SHA256 577430f83caf094f1d9b99c9a3d18d92130fa21e74939d1b528b39c1927a7b0c), searching informal statement, Lean statement, and answer.
- [miniF2F](https://github.com/google-deepmind/miniF2F/tree/f0a20e14c1eeccd859d51bb4c2b3ee487889c303) (504 split blocks including preambles), [ProofNet](https://github.com/zhangir-azerbayev/ProofNet/tree/509ad79710ed4f46ff5c282ed5640c1aa9ac3f30) (99,884 rows including auxiliary outputs), [Compfiles](https://github.com/dwrensha/compfiles/tree/3bea83daec5469bae39cb4db5e2b2143347548c2) (653 contest source files).
- [Trough ATLAS roadmap](https://trough.jackmccarthy.org/roadmap/atlas/), [ATLAS](https://github.com/facebookresearch/atlas-lean) and public GitHub web index, targeted queries below, encompassing publicly indexed theorem/wanted text. These web searches do not claim to be a complete checkout of ATLAS.

Exact corpus predicates and match counts are recorded in `screen.py` and `novelty_scan_raw.txt`. Every query produced zero corpus hits except one broad Compfiles result, [IMO 2018 P1](https://github.com/dwrensha/compfiles/blob/3bea83daec5469bae39cb4db5e2b2143347548c2/Compfiles/Imo2018P1.lean), from the 2018 Q5(b) fingerprint. It concerns perpendicular bisectors meeting a triangle's circumcircle and parallel segments, not a circle sector of radius 18 cut into equal areas. It is an unrelated lexical hit.

All ten public queries below were searched once with each of `site:github.com`, `site:trough.jackmccarthy.org`, and `site:github.com/facebookresearch/atlas-lean`.

| Module | Query |
|---|---|
| Euclid2011Q6b | Euclid 2011 parabola square KLMN area 36 Lean |
| Euclid2011Q10c | Euclid 2011 triangle a² b² ac integer side Lean |
| Euclid2017Q8b | Euclid 2017 solid ABCDPMN volume Lean |
| Euclid2018Q5b | Euclid 2018 sector AOB radius 18 equal areas Lean |
| Euclid2018Q6b | Euclid 2018 Karuna Jorge 297 99 Lean |
| Euclid2018Q7b | Euclid 2018 diagonal WY slope 2 square Lean |
| Euclid2019Q10a | Euclid 2019 Amir Brigitte cards probability Lean |
| Euclid2021Q5b | Euclid 2021 rectangle ABDE equilateral BCD AC AD Lean |
| Euclid2024Q7a | Euclid 2024 Arun Bella circular track 100 150 Lean |
| Euclid2025Q8a | Euclid 2025 Leilei Jerome Farzad probability Lean |

Public results were generic Euclid geometry, generic ATLAS pages, unrelated formal conjectures, and unrelated modeling code. None states the exact ten problems. As all search methods can miss equivalent reformulations, unindexed repositories or other theorem encodings, public wording should be “No exact prior public Lean statement located in the specified bounded search as of 2026-12-26.”

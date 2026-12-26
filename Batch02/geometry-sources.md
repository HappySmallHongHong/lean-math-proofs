# Geometry / analytic geometry — second tranche (10 problems)
 
All ten problems are distinct official Euclid contest subproblems, independently encoded and proved in Lean 4. They are not claims of a new mathematical discovery or of world-first formalization. The source mathematical questions and theorem statements are paraphrased in code comments, not copied as contest prose.

## Source and theorem registry

| Module | Official source (question) | Main declaration and result | Proof method |
|---|---|---|---|
| Euclid2024Q4b.lean | https://cemc.uwaterloo.ca/sites/default/files/documents/2024/2024EuclidContest.html (4b) | `Euclid2024Q4b.coordinates`: C=(4/5,18/5), with existence | Determinant triangle area and intersection equations |
| Euclid2024Q10b.lean | https://cemc.uwaterloo.ca/sites/default/files/documents/2024/2024EuclidContest.html (10b) | `Euclid2024Q10b.balancing_equation`: s²+t²=−4st+2s+2t; thus coefficients d=−4,e=f=2,g=0, with realizable example | Three exact triangle-area equations plus collinearity; eliminate P,Q,X |
| Euclid2025Q4b.lean | https://cemc.uwaterloo.ca/sites/default/files/documents/2025/2025EuclidContest.html (4b) | `Euclid2025Q4b.length_CF`: CF=15/2, with existence | Rigid-motion coordinate model and intersection, Pythagorean distance |
| Euclid2025Q6b.lean | https://cemc.uwaterloo.ca/sites/default/files/documents/2025/2025EuclidContest.html (6b) | `Euclid2025Q6b.projection_length`: BP=672/13, with existence | Two distance-square relations; solve quadratic and rule out other root using foot on AD |
| Euclid2026Q3c.lean | https://cemc.uwaterloo.ca/sites/default/files/documents/2026/2026EuclidContest.html (3c) | `Euclid2026Q3c.intercept_area`: 195, with existence | Determine parabola parameter, factor polynomial and compute base×height/2 |
| Euclid2023Q6b.lean | https://cemc.uwaterloo.ca/sites/default/files/documents/2023/2023EuclidContest.html (6b) | `Euclid2023Q6b.lattice_area`: area 9/10, with existence | Four lattice supporting-line equations; squared side and adjacent-side determinant |
| Euclid2022Q4b.lean | https://cemc.uwaterloo.ca/sites/default/files/documents/2022/2022EuclidContest.html (4b) | `Euclid2022Q4b.possible_perimeters`: exactly 22 or 46, bidirectional | Two adjoining right triangles' common diagonal, factor polynomial, construct both cases |
| Euclid2022Q7b.lean | https://cemc.uwaterloo.ca/sites/default/files/documents/2022/2022EuclidContest.html (7b) | `Euclid2022Q7b.length_AB`: AB=13/7, with existence | Normalize B,C,D collinear; cosine as coordinate relation, factor two quadratics |
| Euclid2022Q8a.lean | https://cemc.uwaterloo.ca/sites/default/files/documents/2022/2022EuclidContest.html (8a) | `Euclid2022Q8a.parameter_value`: a=5/2, with existence | Factor intersection roots; absolute determinant area; eliminate and factor parameter polynomial |
| Euclid2021Q3c.lean | https://cemc.uwaterloo.ca/sites/default/files/documents/2021/2021EuclidContest.html (3c) | `Euclid2021Q3c.triangle_area`: 48, with existence | Vertex fixes the coefficient; distinct intercepts determine triangle base |

Coordinate models are explicit, with physical length positivity, line or segment incidence, and area formulas represented faithfully. Congruence-normalized coordinates remove only translation/reflection/rotation. For 2024 Q10b the equal-area configuration is encoded by the lower triangle STX having area 1 and each of APS/TQC having area 2, these being exact unions of the four regions; the intersection X is encoded by both collinearity equations. Q2023Q6b uses supporting lines, which uniquely determine the intended finite-segment intersections.

See geometry-novelty.md for repository snapshots and bounded duplicate screening (including Mathlib, miniF2F, ProofNet, Lean Workbook, and public GitHub index). The full statements in the currently examined databases did not yield an exact match under the stated search predicates.

## Verification and debugging

Lean 4.19.0 (compiler commit 6caaee842e94), Mathlib v4.19.0 commit c44e0c8ee63ca166450922a373c7409c5d26b00b.

Initial strict compilation found two small errors: Q2022Q8a's existence witness required explicit simplification of an absolute value, and Q2026Q3c required whitespace around two absolute-value expressions. Both were corrected and independently recompiled. A clean second run of all ten final files via `lake env lean -DwarningAsError=true <file>` was used to verify every final proof. The integrated VERIFICATION.txt records the per-file standard axiom audit. Neither numerical native-decision shortcuts nor additional axiom declarations are used; all proofs have actual Lean checked terms. The nineteen main/auxiliary theorems report only `[propext, Classical.choice, Quot.sound]`.


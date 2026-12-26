# Fourth tranche — geometry and combinatorics (10)

Ten distinct CEMC Euclid contest subproblems, independently represented and proved in Lean 4. These are complete answers to the cited questions rather than claims of new mathematics or a world-first formalization. Mathematical inputs are paraphrased in source comments. The coordinate models use Euclidean distances/dot products, area determinants, or exact finite sampling rather than unofficial proof text.

| Module | Official source | Main answer/proof method |
|---|---|---|
| Euclid2015Q5a | [2015 Q5(a)](https://cemc.uwaterloo.ca/sites/default/files/documents/2015/2015EuclidContest.html) | DE=29; coordinate equation plus segment bounds, iff. |
| Euclid2015Q8a | [2015 Q8(a)](https://cemc.uwaterloo.ca/sites/default/files/documents/2015/2015EuclidContest.html) | Exactly k=1,2,5,8,9; all circle/parabola x-coordinate roots and all integer-area witnesses. |
| Euclid2015Q8b | [2015 Q8(b)](https://cemc.uwaterloo.ca/sites/default/files/documents/2015/2015EuclidContest.html) | R/r=(2a+b)/(2a−b); angle-bisector distances and tangent radii. |
| Euclid2016Q6b | [2016 Q6(b)](https://cemc.uwaterloo.ca/sites/default/files/documents/2016/2016EuclidContest.html) | Precisely areas 2400,1350,864; ordered positive arithmetic progression side lengths and Pythagorean equation. |
| Euclid2016Q8a | [2016 Q8(a)](https://cemc.uwaterloo.ca/sites/default/files/documents/2016/2016EuclidContest.html) | Area AECF=302√2; perpendicularity, exact cosine and absolute determinants, with consistent coordinate witness. |
| Euclid2016Q9a | [2016 Q9(a)](https://cemc.uwaterloo.ca/sites/default/files/documents/2016/2016EuclidContest.html) | Exactly 631 length-ten A/B strings avoid ABBA; complete binary mask count. |
| Euclid2016Q9b | [2016 Q9(b)](https://cemc.uwaterloo.ca/sites/default/files/documents/2016/2016EuclidContest.html) | y²=x²+z²; equal positive determinant and dot product of vectors at 45°. |
| Euclid2017Q5b | [2017 Q5(b)](https://cemc.uwaterloo.ca/sites/default/files/documents/2025/2017EuclidContest.html) | Precisely k=1,3,9,11; test right angle at each of three vertices, iff. |
| Euclid2017Q9a | [2017 Q9(a)](https://cemc.uwaterloo.ca/sites/default/files/documents/2025/2017EuclidContest.html) | Mean 10/3; enumerate 24 ordered distinct tuples and sum absolute differences. |
| Euclid2018Q7a | [2018 Q7(a)](https://cemc.uwaterloo.ca/sites/default/files/documents/2018/2018EuclidContest.html) | Probability 4/7; ordered distinct seat triples uniformly weighted, 192 favorable/336 possible. |

## Modeling review
- The 2015 Q8(a) formal horizontal-root lemma explicitly characterizes every intersection for positive k; the two nonzero roots are opposites, so three distinct points iff a positive root exists. Exact area is base times height divided by 2. The existential condition in the main theorem includes positive x and integer m; every successful parameter is witnessed.
- The 2015 Q8(b) circle center constraints use the internal angle bisector of the nondegenerate isosceles triangle, its positive height, incircle tangent to the base, and smaller circle in the apex-side gap as illustrated. Tangency to both equal sides amounts to perpendicular distance equal to the radius.
- In 2016 Q8(a), A,E horizontal and F above them are normalized by reflection. Points C and F lie on a line perpendicular to AF; C and E lie on one perpendicular to AE. The quadrilateral splits along AC into the two triangles whose determinant areas are summed. Domain permits endpoint feet when valid; |AF| and the exact cosine standardize the configuration.
- In 2016 Q9(b), E/F lie in order on AC, with no coincident E,F because their subtended angle is 45°. Endpoints E=A or F=C are permitted. The determinant has magnitude L*y/2 in the chosen orientation.
- The binary-string enumeration retains all 1024 masks, including leading A characters; the seven possible forbidden-pattern starts are checked.
- The finite permutation sample includes each of 24 permutations once; the canoe sample uses labeled positions of the three named participants, each having the same 5! completions, hence uniform weight.

## Compilation
Lean 4.19.0 with Mathlib v4.19.0 (commit c44e0c8ee63ca166450922a373c7409c5d26b00b), using `lake env lean -DwarningAsError=true FILE.lean`. Initial strict check surfaced three unused source-domain assumptions, a missing noncomputable real-area definition marker and rewrite target, and two finite-count recursion limits. Those were corrected and all ten final sources strictly verified. The finite counts use kernel `decide`, not native computation; the logs audit each theorem and show only standard Lean axioms or no axioms. No incomplete proofs or extra axioms.

See geometry-novelty.md, screen.py and novelty_scan_raw.txt for the bounded prior-art screening.

Final rerun: 10/10 exit code 0, 16 public declaration axiom records, all standard or none.

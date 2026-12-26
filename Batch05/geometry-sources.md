# Fifth-tranche geometry, combinatorics and algebra contest problems (10)

Independent Lean encodings of ten official CEMC Euclid subproblems, distinct from the prior 202 modules and previous excluded candidates. Mathematical inputs are paraphrased rather than copying source prose. We make no claim of mathematical originality or worldwide first formalization.

| Module | Official public source | Result |
|---|---|---|
| Euclid2011Q6b | [2011 Euclid Q6(b), p.3](https://cemc.uwaterloo.ca/sites/default/files/documents/2011/2011EuclidContest.pdf) | Precisely a=1/2 or 32/9 for trapezoid area 36, treating side/top intersection regimes. |
| Euclid2011Q10c | [2011 Euclid Q10(c), p.4](https://cemc.uwaterloo.ca/sites/default/files/documents/2011/2011EuclidContest.pdf) | Integer triangle (a,b,c)=(144,135,31) satisfying requested polynomial, explicit positive-area Euclidean coordinate witness. |
| Euclid2017Q8b | [2017 Euclid Q8(b)](https://cemc.uwaterloo.ca/sites/default/files/documents/2025/2017EuclidContest.html) | Solid volume 16/3, exact right-isosceles apex position and realization. |
| Euclid2018Q5b | [2018 Euclid Q5(b)](https://cemc.uwaterloo.ca/sites/default/files/documents/2018/2018EuclidContest.html) | Cut length OP=2√3π iff half-sector area, including segment bound. |
| Euclid2018Q6b | [2018 Euclid Q6(b)](https://cemc.uwaterloo.ca/sites/default/files/documents/2018/2018EuclidContest.html) | Exactly meeting times 27 and 77 seconds; complete piecewise trajectories and turn cases. |
| Euclid2018Q7b | [2018 Euclid Q7(b)](https://cemc.uwaterloo.ca/sites/default/files/documents/2018/2018EuclidContest.html) | Both slopes exist, with sum −8/3; both reflected square orientations. |
| Euclid2019Q10a | [2019 Euclid Q10(a)](https://cemc.uwaterloo.ca/sites/default/files/documents/2019/2019EuclidContest.html) | Amir's probability 7/15, finite conditional independent sample counts. |
| Euclid2021Q5b | [2021 Euclid Q5(b)](https://cemc.uwaterloo.ca/sites/default/files/documents/2021/2021EuclidContest.html) | AB=2√3x and AC/AD=√(7/4), proving both requested parts. |
| Euclid2024Q7a | [2024 Euclid Q7(a)](https://cemc.uwaterloo.ca/sites/default/files/documents/2024/2024EuclidContest.html) | Track circumference 350 and feasible unequal speeds, two consecutive encounters. |
| Euclid2025Q8a | [2025 Euclid Q8(a)](https://cemc.uwaterloo.ca/sites/default/files/documents/2025/2025EuclidContest.html) | Unique pass probabilities 3/5,3/4,2/3; probability at least one fails 7/10. |

## Source modeling and degeneracy review
- 2011 Q6(b): a nonzero parabola with fixed lower intersections x=2,6 and equal endpoint heights at x=0,8. The entire square-boundary four-point regime is either two side intersections at common height 12a in (0,8], or two distinct top intersections symmetric about x=4 (left coordinate t∈[0,4)). At corner overlap both descriptions agree; a=0 and top tangency are excluded exactly because there would not be four distinct points. Each area is the exact ordinary trapezoid formula. Both resulting parameters are explicitly witnessed in the corresponding regime. The source PDF confirms area 36.
- 2011 Q10(c): positive integer sides and exact Cartesian distance-squared equations guarantee an actual nondegenerate triangle, with y>0 and a*y/2>0. The final condition is literally the equation from part (b), not a reformulation which assumes the answer.
- 2017 Q8(b): two perpendicular squares are standardized by rigid motion. The top equilateral-like (right-isosceles) triangle's positive-side coordinate and constraints determine M=(1,1,2). The prism/pyramid decomposition is described geometrically in the source comment: dividing plane ABNP, base rectangle area 2√8, perpendicular height v/√2. The exact volume formula is checked.
- 2018 Q5(b): translates equal halves to triangle area = π18²/12, using its side and exact sine at π/3. The iff verifies 0≤OP≤18, not merely a necessary equation.
- 2018 Q6(b): positions are piecewise linear over entire race, with equality at the two verified times; switch instants included. The answer is incidentally stronger than restricting t to the race interval.
- 2018 Q7(b): equal vector lengths and perpendicularity are exact square constraints, and nonzero diagonal horizontal component reflects slope 2. Both possible side orientations are checked, including both denominators nonzero.
- 2019 Q10(a): distinct labeled cards are uniformly sampled without replacement. Amir wins iff he first repeats on card 2, or repeats on card 3 while Brigitte has two distinct colors. These disjoint events are checked from independent uniform prefixes and pigeonhole bounds (Brigitte has only two colors). Finite counts use kernel reduction.
- 2021 Q5(b): normalized exterior equilateral apex is on the perpendicular bisector of BD; positivity fixes the exterior orientation. Parallelism is a determinant equation. Real square roots give length ratios, with no invalid denominator.
- 2024 Q7(a): positive speed and two positive time intervals encode initial half-circumference encounter and next full circumference relative distance. Witness verifies unequal speeds.
- 2025 Q8(a): the probability equations and [0,1] domain are retained explicitly, excluding extraneous root 2/15. The independent product gives the all-pass complement.

## Verification and debugging
Pinned Lean 4.19.0 / Mathlib v4.19.0 at c44e0c8ee63ca166450922a373c7409c5d26b00b. Actual strict command: `lake env lean -DwarningAsError=true FILE.lean` from pinned Mathlib checkout. Initial checking detected unnecessary tactic sequencing in two proofs, a missing precise pi-bound import/cache for the segment endpoint, two noncomputable real trajectory definitions, and denominators not completely normalized in the square's slope equation. All were corrected and each final file strictly verified. The adjacent logs audit standard Lean axioms only (or no axioms); no unproved declarations, nonstandard axioms, or native decision shortcuts. One alternate algebra candidate (Euclid2025Q9c) is counted in the number/algebra group, not these ten. Unselected reserve candidates are not counted.

See NOVELTY.md, screen.py, novelty_scan_raw.txt for the independent limited prior-art review.

Final clean rerun: 10/10 strict exit code 0; 19 theorem axiom audit records, all standard or none.

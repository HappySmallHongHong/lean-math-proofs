# Third-tranche contest geometry and combinatorics (10)

The ten independently encoded problems are official CEMC Euclid contest subproblems, distinct from the user's existing 81 Lean modules. The mathematical questions are paraphrased. The formalizations solve the published problem using analytic geometry or finite sample-space normalization rather than reproducing official proof text. They are not claims of new mathematical results or a worldwide first.

| Lean module | Official source | Main result |
|---|---|---|
| Euclid2018Q8b | [2018 Euclid Q8(b)](https://cemc.uwaterloo.ca/sites/default/files/documents/2018/2018EuclidContest.html) | Outer rectangle height 1375, with attainable rotation. |
| Euclid2019Q6b | [2019 Euclid Q6(b)](https://cemc.uwaterloo.ca/sites/default/files/documents/2019/2019EuclidContest.html) | Perpendicular diagonals of the right trapezoid with three specified lengths in geometric progression. |
| Euclid2019Q10c | [2019 Euclid Q10(c)](https://cemc.uwaterloo.ca/sites/default/files/documents/2019/2019EuclidContest.html) | The equal positive extreme sum probabilities force p1=p6 and q1=q6. |
| Euclid2021Q7a | [2021 Euclid Q7(a)](https://cemc.uwaterloo.ca/sites/default/files/documents/2021/2021EuclidContest.html) | Both colors appear when stopping at a repeat with probability 4/7. |
| Euclid2023Q5b | [2023 Euclid Q5(b)](https://cemc.uwaterloo.ca/sites/default/files/documents/2023/2023EuclidContest.html) | Side lengths a=24, b=15, with realizable triangle conditions. |
| Euclid2023Q6a | [2023 Euclid Q6(a)](https://cemc.uwaterloo.ca/sites/default/files/documents/2023/2023EuclidContest.html) | Equal-height alternating triangle strips have total shaded area 420. |
| Euclid2023Q7a | [2023 Euclid Q7(a)](https://cemc.uwaterloo.ca/sites/default/files/documents/2023/2023EuclidContest.html) | Conditional probability of both final marbles blue is 10/21. |
| Euclid2024Q9b | [2024 Euclid Q9(b)](https://cemc.uwaterloo.ca/sites/default/files/documents/2024/2024EuclidContest.html) | Exactly 42 nine-step paths ending at displacement +3 have even direction changes. |
| Euclid2025Q5a | [2025 Euclid Q5(a)](https://cemc.uwaterloo.ca/sites/default/files/documents/2025/2025EuclidContest.html) | Exactly 76 lock codes, with exhaustive membership characterization and no duplicates. |
| Euclid2025Q6a | [2025 Euclid Q6(a)](https://cemc.uwaterloo.ca/sites/default/files/documents/2025/2025EuclidContest.html) | Exactly 52 unordered isosceles triples among twelve equally spaced points. |

## Modeling notes

- 2018 Q8(b): the exact bounding box of the rotated 250-by-h rectangle yields two extent equations; c²+s²=1 and acute angle domain, then factorization. The witness verifies the rotation equations.
- 2019 Q6(b): choose coordinates for the right trapezoid, positive lengths and common ratio; the precise diagonal dot product vanishes.
- 2019 Q10(c): the convolution formula for independent draws is explicitly present, and nonnegativity suffices; sum-to-one constraints can be dropped as the theorem is stronger. A weighted square proves equality.
- 2021 Q7(a): first two different colors is equivalent to seeing both before the first repeat. Uniform labeled ordered pairs are enumerated (42 possible, 24 favorable).
- 2023 Q5(b): cosine and sine rules are exact geometric translations of the angle/side conditions. Positive side solution and a coordinate witness for the second triangle are checked; the first triangle uses Q=(0,0), P=(24,0), R=(15/2,15√3/2).
- 2023 Q6(a): similar top-triangle area scales by squared height; sum differences between the odd strip boundaries.
- 2023 Q7(a): given one red and one blue at two fixed positions, the seven remaining labels are exchangeable. Every ordered pair at the last two positions is equally likely (42 possible, 20 favorable).
- 2024 Q9(b): the 512 binary masks correspond to all nine-step paths, six right steps yields displacement 3; adjacent bit differences encode direction changes.
- 2025 Q5(a): each third value k (other than 20 and 30) generates exactly two valid codes. The theorem proves the list contains exactly the original constraints and has no duplicates.
- 2025 Q6(a): minor arc gaps classify chord length exactly; strictly ascending vertex triples enumerate unordered triangle sets once, equilateral counted once.

## Build and debug

Lean 4.19.0, Mathlib v4.19.0 (commit c44e0c8ee63ca166450922a373c7409c5d26b00b).
Actual command per file: `lake env lean -DwarningAsError=true FILE.lean` from pinned Mathlib checkout. Initial tests detected unused domain hypotheses for 2019 Q10(c), missing noncomputable annotations for real area definitions, and stack overflow for the lock-code direct enumeration. All corrected; lock-code proof now uses a classified list with membership iff and no duplicate theorem rather than a giant brute force. A clean final run checked all ten modules with exit status 0. Each per-file log records the `#print axioms` results, covering 19 declarations: only standard Lean axioms `propext, Classical.choice, Quot.sound` or no axioms. Finite counts are computed by proof-producing kernel `decide` or `norm_num`, not a trusted native computation primitive. No incomplete proofs or additional axioms.

See geometry-novelty.md and screening script for bounded prior-art review.

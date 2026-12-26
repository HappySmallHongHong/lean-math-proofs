# Batch07: contest geometry, combinatorics and exact algebra (10)

Ten independently selected official Canadian Intermediate Mathematics Contest subproblems, distinct from the 322 published modules at main commit 7da710f. Mathematical statements are paraphrased and encoded in Lean; no world-first or new mathematical discovery claimed.

| Module | Official source | Complete result |
|---|---|---|
| CIMC2021B2c | [2021 CIMC B2(c)](https://cemc.uwaterloo.ca/sites/default/files/documents/2021/2021CIMC.html) | Radius r=400/81 of the small tangent circle; feasible coordinate witness. |
| CIMC2022B2c | [2022 CIMC B2(c)](https://cemc.uwaterloo.ca/sites/default/files/documents/2022/2022CIMC.html) | Area criterion 7n−2m=1011 and two distinct valid pairs (100,173), (107,175). |
| CIMC2022B3c | [2022 CIMC B3(c)](https://cemc.uwaterloo.ca/sites/default/files/documents/2022/2022CIMC.html) | All scooter speeds giving requested probability: 10<x≤120/11. Actual meeting-time iff and exact counting bounds. |
| CIMC2023B2d | [2023 CIMC B2(d)](https://cemc.uwaterloo.ca/sites/default/files/documents/2023/2023CIMC.html) | 143 distinct four-digit reverse-digit sum outputs; digit sum and finite membership iff. |
| CIMC2024A5 | [2024 CIMC A5](https://cemc.uwaterloo.ca/sites/default/files/documents/2025/2024CIMC.html) | Exactly 55,65,73,85,97 occur in five cells, count 5. |
| CIMC2024A6 | [2024 CIMC A6](https://cemc.uwaterloo.ca/sites/default/files/documents/2025/2024CIMC.html) | Probability 29/35 for qualifying diameter pair; exact perfect-matching enumeration. |
| CIMC2024B1c | [2024 CIMC B1(c)](https://cemc.uwaterloo.ca/sites/default/files/documents/2025/2024CIMC.html) | c=20, with actual integer diagram-domain iff. |
| CIMC2024B2d | [2024 CIMC B2(d)](https://cemc.uwaterloo.ca/sites/default/files/documents/2025/2024CIMC.html) | 171 positive integer distance triples, exact membership iff. |
| CIMC2025A6 | [2025 CIMC A6](https://cemc.uwaterloo.ca/sites/default/files/documents/2026/2025CIMC.html) | 1668 attainable integers; exact real-floor reachable criterion n mod 17≤13 and witnesses for every residue. |
| CIMC2025B2d | [2025 CIMC B2(d)](https://cemc.uwaterloo.ca/sites/default/files/documents/2026/2025CIMC.html) | Exactly 123 terminating lists of length ten, with prefix safety iff. |

## Source fidelity and modeling
- 2021 B2(c): circle centers are standardized relative to the common tangent line, the smaller center is between projected larger centers as illustrated. Squared center distances encode the three external tangencies; the witness supplies positive radius and positions.
- 2022 B2(c): intersect the two lines with the axes; nested right triangles have areas 4m and 14n because 100≤m<n. Their difference is the quadrilateral area, with two original integer witnesses.
- 2022 B3(c): `Meet` is an existential real meeting time with both positions identical and in the traversed segment. Equivalence to nonnegative start gap d=h−b and x(d+8)≤120 is checked in both directions. The weighted sum counts each possible gap d∈[0,59] with exactly 60−d ordered start pairs. The lower, upper, and exact pointwise comparisons to cutoffs 4,2,3 prove the unique requested probability interval.
- 2023 B2(d): decimal digit equality and both nonzero end-digit constraints are explicit; the digit sums lemma proves every permitted sum pair is attainable. The image finite set includes precisely all four-digit outputs, not all generating integers, and removes repetitions.
- 2024 A5: each seven-column row's affine formula is obtained by applying the actual previous-two-column sum recurrence. Frequency counts every cell in all 95 rows, and the output filter restricts to the two-digit numbers.
- 2024 A6: opposite points under random labeling induce uniformly weighted perfect matchings (each matching has 4!·2⁴ label assignments). The `CanonicalMatching` inductive specification describes choosing the partner of the first remaining label and matching the rest. `matching_spec` proves enumeration iff this exact specification, with `Nodup`; qualifying pairs test both possible multiple-of-3/even orientations, including when label 6 serves either.
- 2024 B1(c): area formula sums the two triangles on the horizontal diagonal; valid drawn geometry requires c>4 so P and R are on opposite sides (c=4 is degenerate). A separate integer-domain corollary explicitly checks the source; the more general numeric area-expression theorem is stronger and does not assert geometric validity for c≤4.
- 2024 B2(d): actual time equation multiplied by 24. The checked classification extracts half of even jogging distance and the walking distance; a finite image and membership iff characterize all actual triples without duplication.
- 2025 A6: uses exact real `Int.floor` including all integer and fractional parts. Periodicity and fractional bound proved; 14 rational witnesses attain all residues 0..13. Bidirectional real-x reachability and finite membership characterize the original property.
- 2025 B2(d): first nine entries must be from {1,2} with no earlier 22; binary mask 0..511 represents their nine positions with leading zeros. The checked prefix membership iff enforces exactly no adjacent true bits. A tenth entry 3 is permitted after any safe prefix; a tenth entry 2 is permitted exactly when the safe prefix ends 2. These are disjoint terminal lists.

## Verification
Pinned Lean 4.19.0 and Mathlib v4.19.0 at c44e0c8ee63ca166450922a373c7409c5d26b00b. Strict command: `lake env lean -DwarningAsError=true FILE.lean`. Initial checks found missing floor instance import, real fractional-part simplification, two finite image proof shape errors, finite enumeration recursion limits, unused matching recursion variable, and inefficient real arithmetic in a large finite-sum context. All corrected; stronger finite matching and prefix membership theorems added after independent review. [Consolidated verification logs](VERIFICATION.txt) audit all printed declarations using standard Lean axioms or no axioms, no incomplete proof or additional axiom, no native decision shortcuts. See [geometry-novelty.md](geometry-novelty.md), [geometry fingerprint script](geometry-screen.py) and [counts](geometry-screen-counts.txt).

Final clean strict rerun: 10/10 exit code 0; 32 printed declaration axiom records, all standard or none.

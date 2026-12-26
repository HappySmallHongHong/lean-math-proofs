# Batch06: contest geometry and combinatorics (10)

Nine CSMC problems independently selected and formally proved, plus one previously archived Euclid reserve not previously included in the user's 262-module baseline. The duplicate CSMC2024B2c initially selected is excluded because another group selected it; the replacement CSMC2022A5 is distinct. No claim of worldwide first formalization.

| Lean module | Official source | Result and proof model |
|---|---|---|
| CSMC2022A4 | [2022 CSMC A4](https://cemc.uwaterloo.ca/sites/default/files/documents/2022/2022CSMC.html) | BC=336 by right-triangle cosines and double-angle identity. |
| CSMC2022A5 | [2022 CSMC A5, PDF p.2](https://cemc.uwaterloo.ca/sites/default/files/documents/2022/2022CSMC.pdf) | AP=√15/2, with feasible PQ=17/2. Coordinate model from official diagram. |
| CSMC2023B1d | [2023 CSMC B1(d)](https://cemc.uwaterloo.ca/sites/default/files/documents/2023/2023CSMC.html) | PQ=13 iff equal trapezoid areas, with attainable witness. |
| CSMC2023B2b | [2023 CSMC B2(b)](https://cemc.uwaterloo.ca/sites/default/files/documents/2023/2023CSMC.html) | Maximum lattice-line intercept b=24, exact coordinate-bijection encoding and cardinality bound. |
| CSMC2023B2c | [2023 CSMC B2(c)](https://cemc.uwaterloo.ca/sites/default/files/documents/2023/2023CSMC.html) | Largest gap endpoint n=27/94, universal no-lattice-point proof and endpoint witness. |
| CSMC2024A5 | [2024 CSMC A5](https://cemc.uwaterloo.ca/sites/default/files/documents/2025/2024CSMC.html) | Inner hexagon area √2700/7, with t=7 proved smallest and n=2700 unique at t=7. |
| CSMC2025A5 | [2025 CSMC A5](https://cemc.uwaterloo.ca/sites/default/files/documents/2026/2025CSMC.html) | Exactly θ=360√(5/21) degrees, with positive heights and original angle domain. |
| CSMC2025B2b | [2025 CSMC B2(b)](https://cemc.uwaterloo.ca/sites/default/files/documents/2026/2025CSMC.html) | TR=25 iff angle constraint, exact dot/determinant. |
| CSMC2025B2c | [2025 CSMC B2(c)](https://cemc.uwaterloo.ca/sites/default/files/documents/2026/2025CSMC.html) | W=(81/8,117/8), using angle-domain, multiple-angle, and line-incidence equations. |
| Euclid2025Q8b | [2025 Euclid Q8(b)](https://cemc.uwaterloo.ca/sites/default/files/documents/2025/2025EuclidContest.html) | 91 ordered palindrome pairs; exact finite-digit predicate and cardinality. Restored unchanged original archive, strict recheck and current public screening. See [reserve source record](euclid-q8b-source.md). |

## Source fidelity and checked claims
- 2022 A4: the two right triangles share AC=625, cos DAC=600/625, DAC acute. The original double-angle relation gives BC=625 sin(2·DAC).
- 2022 A5: P,Q,C,D collinear on the chord line, CP=DQ=1 and all in diagram order. A,B on the same side, perpendicular feet P,Q. Center O is AB midpoint and radius √19, so diameter and chord point radii yield the two exact equations. The second circle-line point R is not needed. The witness obeys both constraints.
- 2023 B1(d): coordinate lines for a right trapezoid with sides 7,17 and height 10, and P,Q parallel to bases; the two exact trapezoid areas are compared.
- 2023 B2(b): proved bidirectional equivalence of original lattice-coordinate constraints to a unique k∈{1,...,33} with y=5k+b. A finite-set cardinal bound establishes all b with ≥15 points are ≤24, and b=24 satisfies it.
- 2023 B2(c): strict half-integer rectangle boundaries are equivalent to integer coordinates 1..99. The contradiction uses exact integer inequalities from rational bounds, not floating sampling; the endpoint witness (94,28) excludes any greater gap endpoint.
- 2024 A5: six equal interior angles imply 120°. Normalize F,E to the horizontal length-6 side and divide y coordinates by √3. Each of the six diagonals' line equations is represented, their adjacent intersections solved, and the exact shoelace area is multiplied by √3. The minimal positive denominator is independently proved over naturals by squared area and excluding t<7; pair existence and uniqueness at t=7 are checked.
- 2025 A5: sector arc lengths yield base radii θ/360 and 2θ/360; unit slant height, positive cone heights and equal volume after canceling π/3 exactly represent the given geometry. The angle iff includes witnesses satisfying all original domain inequalities.
- 2025 B2(b): QT=3, PQ=4, TR=t>0 and the diagram gives angle 45° between PT and PR, hence positive determinant equals dot product.
- 2025 B2(c): interior φ=∠WXY is strictly between 0 and π/8 (as 4φ=∠YXZ is acute). The ray from X to W has angle 3φ; the dot/determinant incidence with direction (cos 3φ,sin 3φ), actual line YZ, and segment x range are retained. Argument uses double/triple angles and positivity to obtain unique coordinates.
- Euclid reserve: see original source note; its bytes were preserved, and current exact search plus compile repeated. It was not counted with earlier batches.

## Verification
Pinned Lean 4.19.0, Mathlib v4.19.0 commit c44e0c8ee63ca166450922a373c7409c5d26b00b. Actual compilation `lake env lean -DwarningAsError=true FILE.lean`. Initial hexagon area proof required explicit simplification of the positive absolute value; corrected. All ten final files compile with strict warnings. Logs show only standard Lean axioms or no axioms. No incomplete proof, custom axiom or native decision primitive. Finite counts use kernel proofs. The excluded duplicate is kept separately and not included in any count.

See NOVELTY.md and reproducible scan files for bounded public prior-art review.

Final clean strict rerun: 10/10 exit code 0; 17 theorem axiom records, all standard or none.

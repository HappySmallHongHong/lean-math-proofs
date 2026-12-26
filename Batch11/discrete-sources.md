# Batch 11 — ten discrete mathematics propositions

Prepared 2026-12-26. All ten primary mathematical problems were published
in *Crux Mathematicorum*, Canadian Mathematical Society educational
problem-solving journal (ISSN 1496-4309). Independently authored
mathematical restatements and Lean proofs, not claims of new mathematics
or newly published research theorems. No original article text or
figures are reproduced.

| Module | Primary source and earlier provenance | Mathematical scope and method |
|---|---|---|
| CruxMA92 | [46(9), p.436, MA92](https://cms.math.ca/wp-content/uploads/2020/11/CRUXv46n9.pdf#page=3); [solution 47(4), p.174](https://smc.math.ca/wp-content/uploads/2021/05/CRUXv47n4-b.pdf#page=8). Originally American Regions Mathematics League (ARML) 2019 Team P2. | Minimum twelve photos of eight students with each photo containing 2 or 3 students and every pair appearing exactly once. Model arbitrary indexed finite family of student finsets. Sum pair incidences for each student =7; odd row degree implies at least one two-student photo per student, so at least four two-person photos. Double-count all incidences to get 2n₂+6n₃=56 and n₂+n₃≥12. Explicit twelve-photo design from affine-plane lines with one point removed, fully kernel-checked. |
| CruxMA95 | [46(9), p.436, MA95](https://cms.math.ca/wp-content/uploads/2020/11/CRUXv46n9.pdf#page=3); [solution 47(4), p.176](https://smc.math.ca/wp-content/uploads/2021/05/CRUXv47n4-b.pdf#page=10). Originally 36th Blundon Mathematical Contest 2019 Q3. | Sum 1+2+…+2019+…+2+1 has exactly prime factors 3 and 673 (as distinct prime divisors). General inductive mountain sum n², specialize 2019²=(3·673)², certify primes and use divisibility of product. |
| CruxMA102 | [47(1), p.4, MA102](https://cms.math.ca/wp-content/uploads/2021/02/CRUXv47n1-c.pdf#page=5); [solution 47(6), p.278](https://cms.math.ca/wp-content/uploads/2021/07/CRUXv47n6-b.pdf#page=8). Originally Australian Mathematics Competition 2014 Intermediate Q29 (I29). | All positive a<b with exactly337 matchsticks in an a×b unit-cell rectangular grid satisfy 2ab+a+b=337. Classify five grids (1,112),(2,67),(4,37),(7,22),(12,13) and sum areas=704. Bound a≤12 by multiplication inequalities, then exact arithmetic case split and kernel sum. |
| CruxMA103 | [47(1), p.4, MA103](https://cms.math.ca/wp-content/uploads/2021/02/CRUXv47n1-c.pdf#page=5); [solution 47(6), p.278](https://cms.math.ca/wp-content/uploads/2021/07/CRUXv47n6-b.pdf#page=8). Originally Australian Mathematics Competition 2014 Senior Q26 (also Junior Q30). | Largest three-digit decimal integer equal to hundreds digit plus tens digit squared plus units digit cubed is598. Bounded three-digit cases verified in kernel; explicit witness (5,9,8). |
| CruxMA104 | [47(1), p.4, MA104](https://cms.math.ca/wp-content/uploads/2021/02/CRUXv47n1-c.pdf#page=5); [solution 47(6), p.280](https://cms.math.ca/wp-content/uploads/2021/07/CRUXv47n6-b.pdf#page=10). Originally Australian Mathematics Competition 2014 Senior Q25. | The fifth term of a₁=2,aₙ₊₁=2^aₙ is first greater than 1000^1000. Lean zero-index tower has terms 2,4,16,65536 at indices0–3, all ≤ threshold; index4=2^65536, which exceeds threshold via 1000^1000<(2^10)^1000<2^65536. |
| CruxMA105 | [47(1), p.4, MA105](https://cms.math.ca/wp-content/uploads/2021/02/CRUXv47n1-c.pdf#page=5); [solution 47(6), p.280](https://cms.math.ca/wp-content/uploads/2021/07/CRUXv47n6-b.pdf#page=10). Originally Australian Mathematics Competition 2014 Junior Q27. | In eighteen equally spaced circular points, eleven chosen guarantee a rectangle, ten need not. Nine antipodal pairs represented by Fin9×Bool; a cyclic rectangle is exactly two included antipodal pairs by the standard diameter criterion, also explained in the source. Formal combinatorial part shows if ≤1 full pair then at most10 selected, and exhibits ten-point selection with only one full pair. |
| CruxMA106 | [47(2), p.72, MA106](https://cms.math.ca/wp-content/uploads/2021/03/CRUXv47n2.pdf#page=5); [solution 47(7), p.329](https://cms.math.ca/wp-content/uploads/2021/09/CRUXv47n7-b.pdf#page=7). Originally University of Cape Town Mathematics Competition 2012 Grade12 Q27. | Digit sum of 1+11+101+1001+…+10^51+1 (last term has fifty zero digits between the ones) equals58. Define 1+Σ_{i=1}^{51}(10^i+1), prove equality with explicit list of base-10 digits [2,6] followed by fifty ones, use actual mathlib Nat.digits and sum. Finite identities verified in kernel. |
| CruxMA107 | [47(2), p.72, MA107](https://cms.math.ca/wp-content/uploads/2021/03/CRUXv47n2.pdf#page=5); [solution 47(7), p.329](https://cms.math.ca/wp-content/uploads/2021/09/CRUXv47n7-b.pdf#page=7). Originally University of Cape Town Mathematics Competition 2013 Grade12 Q27. | A cube cut into identical grid-cubes with five faces painted red has52 exactly-two-red-face cubes; then side subdivision count is8, unpainted little cubes252. One-cell case plainly cannot give52; parameterize side as n+2, red count by boundary axes and bottom face, prove exact membership in disjoint products, cardinalities 8n+4 and n²(n+1), solve n=6. |
| CruxMA108 | [47(2), p.72, MA108](https://cms.math.ca/wp-content/uploads/2021/03/CRUXv47n2.pdf#page=5); [solution 47(7), p.330](https://cms.math.ca/wp-content/uploads/2021/09/CRUXv47n7-b.pdf#page=8). Originally University of Cape Town Mathematics Competition 2013 Grade12 Q29; [Shawn Godin, “Revisiting MA108”, 48(5), p.251](https://cms.math.ca/wp-content/uploads/2022/05/Wholeissue_48_5.pdf#page=11). | For positive natural a,b,c,d satisfying ab+cd=38, ac+bd=34, ad+bc=43, their sum is18. Factor sum of last two equations as (a+b)(c+d)=77, with factors≥2, finite divisor check; separately exhibit (2,5,7,4) satisfying all equations to establish viability, addressing the existing published editorial caveat. Not a claim of classifying all quadruples. |
| CruxMA109 | [47(2), p.72, MA109](https://cms.math.ca/wp-content/uploads/2021/03/CRUXv47n2.pdf#page=5); [solution 47(7), p.330](https://cms.math.ca/wp-content/uploads/2021/09/CRUXv47n7-b.pdf#page=8). Originally University of Cape Town Mathematics Competition 2016 Grade12 Q26. | Ten equal spheres in a regular tetrahedron have24 contacts. Model centers by nonnegative barycentric integer quadruples totaling2, using regular tetrahedron corner vectors (1,1,1),(1,−1,−1),(−1,1,−1),(−1,−1,1). Exact squared distance8 corresponds to one unit edge transfer; radius is half that length. Kernel counts ten distinct centers, no overlap, 48 ordered contacts; symmetry and no reflexive contact imply24 unordered contacts. |

## Prior-art screening (2026-12-26)

Baseline repository main bf04d78bbed7c4a5a8ad67bb1b7e73994cb5f387
(562 main modules). No accepted source identifiers in baseline. Local
pinned mathlib and Archive, miniF2F, ProofNet, CompFiles and full
combined Lean Workbook/Workbook Plus (140,214 statement entries,
including incomplete statements) queried. Natural-language/formula
fingerprints: eight students and pair/selfie designs, 2017/2018/2019
mountain prime divisors, 337-matchsticks / 2ab+a+b=337, hundreds digit
plus square of tens and cube of units, 1000^1000 power tower,
eighteen points / circle rectangles, 1+11+101+1001 with50 zeros, five
painted cube sides and52 two-red cubes, equations 38/34/43, ten spheres
regular tetrahedron. Own full regex scan returned zero relevant matches,
two unrelated MA95 year-number fractions (Workbook Plus7744/9331)
and six unrelated MA102 broad inequality matches. Targeted source/ID
search of local Lean libraries and baseline returned no relevant hits.
Independent reviewer repeated statement and original-source screening.

Public indexed search paired each original problem ID, contest
name/year/problem number in table, normalized formulas, and "Lean",
"theorem", "GitHub", "formalization"; Trough/ATLAS and indexed public
Lean repositories/benchmarks were examined. Results were ordinary
mathematical source statements/solutions, or unrelated entries, not
precise prior Lean declarations (including incomplete declarations).
The search is bounded evidence, not proof of worldwide absence or a
claim of formalization priority.

MA101 (max visible 153 dots on 27 dice; Crux47(1) p4, original
AMC2014 Intermediate Q21) independently verified but reserved,
outside these ten. MA176 and MA182 from earlier batches also remain
uncounted. Inactive failed debugging drafts/logs are excluded from
the accepted modules.

## Verification

Lean 4.19.0; pinned mathlib c44e0c8ee63ca166450922a373c7409c5d26b00b.
All ten accepted sources individually passed
`lake env lean -DwarningAsError=true <absolute-file>`. The ten
matching actual final log files report only subsets of propext,
Classical.choice and Quot.sound. No admitted theorem, native_decide
or custom global axiom. Finite arithmetic/combinatorial counts use
kernel evaluation. SHA256SUMS records ten accepted source hashes.

No new confirmed journal erratum claimed. MA108's solvability issue
was already explicitly discussed and corrected in the source's
editorial follow-up; our proof independently includes a witness.

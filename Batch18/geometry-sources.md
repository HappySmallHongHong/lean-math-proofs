# Batch18 – official CEMC competition sources and formal model scopes

These are independent mathematical restatements of the exact publicly released subparts. The linked official PDF, not copied source text, is the reference. Geometry uses Cartesian/algebraic models; no claim is made to have formalized the whole of synthetic geometry.

| Module | Official source | Exact target and model |
|---|---|---|
| Fryer2010Q4d | [2010 Fryer Q4(d)](https://cemc.uwaterloo.ca/sites/default/files/documents/2010/2010FryerContest.pdf) | Every six-digit decimal palindrome has uniquely determined leading digits a,b,c (a=1..9, b,c=0..9); mirrored integer 100001a+10010b+1100c; injectivity proof and exact count of 91-multiples =90. |
| Fryer2011Q3c | [2011 Fryer Q3(c)](https://cemc.uwaterloo.ca/sites/default/files/documents/2011/2011FryerContest.pdf) | The stipulated digit-product map fixes a one-digit number, agrees with the process for a two-digit number, and reaches a single digit in at most four steps on every input 10..99. Terminal 4 iff initial number is 14,22,27,39,41,72,89,93,98. Kernel finite decision. |
| Fryer2012Q3d | [2012 Fryer Q3(d)](https://cemc.uwaterloo.ca/sites/default/files/documents/2012/2012FryerContest.pdf) | Alternating row orientation changes only order, six consecutive integers per row r=1,2,...; row sum in strict open interval (10000,20000) iff 279≤r≤555, count277. |
| Galois2010Q4b | [2010 Galois Q4(b)](https://cemc.uwaterloo.ca/sites/default/files/documents/2010/2010GaloisContest.pdf) | Arbitrary Cartesian A,B,C; D midpoint of BC, E one third from A to C, F three quarters from A to D. Absolute determinant area of ABC is 24 times DEF; given DEF area17 gives ABC408. |
| Galois2011Q3d | [2011 Galois Q3(d)](https://cemc.uwaterloo.ca/sites/default/files/documents/2011/2011GaloisContest.pdf) | Rectangle normalized with A=(0,0), B=(0,16), P=(b,16), T=(2b,16), Q=(2b,q), D=(d,0), R=(d,r). All relevant squared lengths and collinearity constraints specified; the unused angle constraint follows from PA20, PQ15, AQ25. The exact squared-distance equality QR²=RD² gives equality of the nonnegative lengths. |
| Galois2012Q3c | [2012 Galois Q3(c)](https://cemc.uwaterloo.ca/sites/default/files/documents/2012/2012GaloisContest.pdf) | Slope m, positive intercepts p and q, line equation through (2,6) and both intercepts, area pq/2=25. Existential feasibility iff m=-2 or -9/2; both witnesses supplied. |
| Hypatia2010Q3cd | [2010 Hypatia Q3(c,d)](https://cemc.uwaterloo.ca/sites/default/files/documents/2010/2010HypatiaContest.pdf) | Normalize square A=(0,4), B=(4,4), C=(4,0), D=(0,0). E=(u,v) below AB, distances to A and B both4; P=(X,Y) lies on AC and parameterized segment BE. Horizontal distance to BC x=4-X. Derive x=2√3−2 and absolute determinant area APE=8√3−12. |
| Hypatia2011Q2d | [2011 Hypatia Q2(d)](https://cemc.uwaterloo.ca/sites/default/files/documents/2011/2011HypatiaContest.pdf) | Exact natural-number set of two-digit values whose tens/units digits are 1..8 and which are not multiples of11; membership equivalence and finite exact sum 2772. |
| Hypatia2012Q1c | [2012 Hypatia Q1(c)](https://cemc.uwaterloo.ca/sites/default/files/documents/2012/2012HypatiaContest.pdf) | Positive half-diagonal and edge lengths. Cross at T orthogonally with PT32, QT24, QR51; diagonal ratio QS:PR=12:11, four exact Pythagorean equations. Unique perimeter234. |
| Hypatia2012Q3c | [2012 Hypatia Q3(c)](https://cemc.uwaterloo.ca/sites/default/files/documents/2012/2012HypatiaContest.pdf) | Integer abscissas p,q,r of distinct vertices on y=x². The right angle at Q is zero dot product of QP,QR; factor yields (p+q)(r+q)=-1; integer unit classification gives 2q+p+r=0. |

The proofs use no source solution text. Python calculations were exploratory only; the final target theorem and finite calculations are proved by Lean kernel computation or proof-producing tactics.


# Bounded prior-formalization review, 2026-12-27

Baseline: published 982-module archive restored for Batch18; checked exact source identifiers across CATALOG and historical manifests. No FGH 2010–12 sources in this baseline. Full fixed Lean Workbook/Plus SHA256 577430f83caf094f1d9b99c9a3d18d92130fa21e74939d1b528b39c1927a7b0c; local screen covers its natural-language and formal statements (including unfinished statements), proofs, miniF2F, ProofNet Lean and JSONL, Compfiles, pinned Mathlib and published Lean files. Reproducible fingerprints and hits in screen.py/screen.log.

Public indexed search used exact year/contest titles and the individual mathematical fingerprints listed below together with Lean / Lean4 / GitHub / Pith / formalization. Additional individual queries combined exact distinctive constants and expressions with public indices restricted to github.com, atlas.axiommath.ai, pith.science, lefttosolve.com, leanprover-community.github.io, the-omega-institute.github.io, leansearch.net and github.io. Returned results were unrelated ordinary contest/number/geometric material and unrelated formalization projects. No exact or directly subsuming publicly indexed Lean problem identified.

| ID | Distinctive target screen |
|---|---|
| Fryer2010Q4d | six-digit palindrome divisible by 91; 100001/10010/1100 |
| Fryer2011Q3c | repeated digit-multiplication stopping at 4; list 14,22,27,39,41,72 |
| Fryer2012Q3d | six consecutive integers in rows, row sums 10000..20000, 279..555, count277 |
| Galois2010Q4b | area DEF=17, midpoint/AE:EC/AF:FD, asks ABC |
| Galois2011Q3d | QR=RD, rectangle, PA20/AQ25/QP15 |
| Galois2012Q3c | positive intercepts, point(2,6), area25 and slopes |
| Hypatia2010Q3cd | square/equilateral, area APE, 2√3−2/8√3−12 |
| Hypatia2011Q2d | two-digit numbers excluding 0,9,11-multiples, sum2772 |
| Hypatia2012Q1c | orthogonal quadrilateral diagonals QR51,PT32,QT24, ratio12:11 |
| Hypatia2012Q3c | integer parabola right angle at Q, 2q+p+r=0, orthogonality polynomial |

These are carefully delimited mathematical statements using standard prior library lemmas, not claims that their generic theory is new. Exact indexed source names and fingerprints are checked conservatively. The finite corpus and public web search cannot establish worldwide novelty or inspect non-indexed/private code. A precise stronger or unfinished prior formal statement, if found, excludes the corresponding item from the qualified-new count.

## Reviewed broad baseline hits
- Batch17/COMC2022A2 is the least six-digit palindrome divisible by 12, using the same generic decimal encoding. It does not state or cover the exact count of six-digit palindromes divisible by 91.
- Batch06/CSMC2023B1d concerns equal-area upper/lower trapezoids in a different coordinate configuration. It is not the CEMC 2010 triangle DEF area ratio or its classification.
These generic/numerical overlaps are not precise prior statements of the new targets. The canonical Workbook/Plus, miniF2F, ProofNet Lean, Compfiles, and Mathlib passes have zero query hits for all ten candidates.


# Candidate exclusions and scope
No definite public exact prior was found in the initial ten selected candidates from this previously unused contest year range. Unselected reserves (not counted or asserted novel): Hypatia2011Q1d (coordinate polygon area), Galois2011Q2c (coin scores), Galois2012Q4c (grid Manhattan median), Fryer2011Q2c (integer isosceles area), Galois2010Q4c (barycentric concurrency), and Fryer2012Q4c (rounded cube region volume). The generic median/minimizer or volume theorem route was avoided in favor of more exact source models and explicit verified statements.

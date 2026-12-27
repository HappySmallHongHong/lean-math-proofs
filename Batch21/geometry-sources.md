# Batch21 geometry/group – source-specific CEMC contest targets

The source contest problem PDFs are organizer's released public exact problem statements; cite links, not redistributed PDF text. All coordinate/area models are explicit elementary mathematical reductions, not assertions that a full synthetic geometry library has been formalized.

| Module | Exact official primary source | Formal model / conclusion |
|---|---|---|
| Fryer2006Q4c | [2006 Fryer Q4(c), p2](https://cemc.uwaterloo.ca/sites/default/files/documents/2006/2006FryerContest.pdf) | Enumerate exactly n∈[0,2006] with all four decimal places different from 7. Zero contributes zero and leading padding zeros cannot introduce 7. Exact sum 1426337, by proof-producing kernel decision. |
| Galois2006Q4c | [2006 Galois Q4(c), p2](https://cemc.uwaterloo.ca/sites/default/files/documents/2006/2006GaloisContest.pdf) | Four-digit N with nondecreasing digits 1≤a≤b≤c≤d≤9, difference P = reverse(N)−N, four-place reversal Q of P allowing leading zero. Prove possible sums 0,10890,10989 and concrete witnesses, reduction to gaps u=d−a and v=c−b. |
| Hypatia2006Q2c | [2006 Hypatia Q2(c), p1](https://cemc.uwaterloo.ca/sites/default/files/documents/2006/2006HypatiaContest.pdf) | Three adjacent right triangles ABE,BCE,CDE, each with 60° at E and AE=24. The union is ABCD because 3×60°=180°, E on AD. The successive adjacent legs BE,CE,DE are half of preceding hypotenuses; opposite legs AB,BC,CD are √3/2 times corresponding hypotenuses. Sum the three exact right-triangle areas, 189√3/2. |
| Galois2007Q4c | [2007 Galois Q4(c), p2](https://cemc.uwaterloo.ca/sites/default/files/documents/2007/2007GaloisContest.pdf) | Green/pink/violet/red 3,4,8,9 cm; at least 81 each, total 2007 cm; subtract base 1944, extras 3a+4b+8c+9d=63. Exact finite list membership iff length constraint, no duplicate tuples (unordered rods encoded by four multiplicities), 82 possibilities. |
| Hypatia2007Q4c | [2007 Hypatia Q4(c), p2](https://cemc.uwaterloo.ca/sites/default/files/documents/2007/2007HypatiaContest.pdf) | Unit circles Q,S tangent to baseline, radius-r middle R tangent to baseline and all three unit circles, P upper tangent to Q,S,R. Symmetry follows from equal distances to Q,S and from equal center heights for Q,S. Coordinates Q=(-x,1), S=(x,1), R=(0,r), P=(0,1+y) with y positive. Pair tangencies impose x²+(1−r)²=(1+r)², x²+y²=4, 1+y−r=1+r; unique positive radius (√5−1)/2. Explicit feasible centers include x>1 (Q,S interior disjoint). The source baseline and outer triangle are understood via their tangent lines; not a full Lean incidence diagram. |
| Galois2008Q3c | [2008 Galois Q3(c), p1](https://cemc.uwaterloo.ca/sites/default/files/documents/2008/2008GaloisContest.pdf) | Three questions, 20 students, x≥y≥z and x+y+z≥40 with x≤20. Eight disjoint exact answer-pattern populations, natural counts sum 20. Prove lower bound x+y+z−40 and attainable by setting exactly-one/zero cells 0, exactly-two cells 20−z,20−y,20−x, and all-three remaining. Constructive sharp result. |
| Galois2008Q4b | [2008 Galois Q4(b), p2](https://cemc.uwaterloo.ca/sites/default/files/documents/2008/2008GaloisContest.pdf) | Initial 1..10, legal choice has a distinct remaining positive divisor, forced opponent removes all remaining divisors after choosing. Enumerate all possible legal choices and terminal scores, remaining list decreases each step because chosen item removed; depth 10 sufficient. Max 40; explicit legal sequence (7,9,6,10,8) checked and terminal. |
| Fryer2009Q4c | [2009 Fryer Q4(c), p2](https://cemc.uwaterloo.ca/sites/default/files/documents/2009/2009FryerContest.pdf) | Define rep recursively (k repetitions of digit2), sum rep(1)..rep(101), prove sum has 101 digits then exact centered digit 3. Both arithmetic claims kernel-decided. |
| Galois2009Q2c | [2009 Galois Q2(c), p1](https://cemc.uwaterloo.ca/sites/default/files/documents/2009/2009GaloisContest.pdf) | Square vertices A=(6,9), B=(12,6), C=(t,0), D=(3,3); E intersection AB and OD. Opposite horizontal side-vector relation gives t−3=6, AB line 2y=24−x, OD line y=x. Exact Euclidean distance sum EB+BC+CD+DE = 8√5+5√2. |
| Hypatia2009Q4b | [2009 Hypatia Q4(b), p2](https://cemc.uwaterloo.ca/sites/default/files/documents/2009/2009HypatiaContest.pdf) | Tetrahedron CXYZ cut from right equilateral prism edge 12,height16. Three midpoints imply CX=CY=XY=6,CZ=8 and right edge gives XZ=YZ=10. Equilateral face CXY altitude h=3√3 and isosceles XYZ altitude g=√91 derive via Pythagoras h²+3²=6², g²+3²=10². Remaining right faces each area 24; exact surface 48+9√3+3√91. |

Finite searches use kernel proof-producing computation (ordinary `decide`), no native computation trust. Exact official source links and page/subpart references are supplied; raw PDFs for local source inspection only.

Cross-checks against official solution PDFs separately retrieved and inspected:
- [2006 Galois solutions](https://cemc.uwaterloo.ca/sites/default/files/documents/2006/2006GaloisSolution.pdf), Q4(c), pp6–7: explicitly includes P=Q=0 when all digits equal and both nonzero sums.
- [2006 Hypatia solutions](https://cemc.uwaterloo.ca/sites/default/files/documents/2006/2006HypatiaSolution.pdf), Q2(c): exact area 189√3/2.
- [2007 Galois solutions](https://cemc.uwaterloo.ca/sites/default/files/documents/2007/2007GaloisSolution.pdf), Q4(c): 82 sets.
- [2007 Hypatia solutions](https://cemc.uwaterloo.ca/sites/default/files/documents/2007/2007HypatiaSolution.pdf), pp7–8 Q4(c): exact tangency construction and radius (√5−1)/2.
- [2008 Galois solutions](https://cemc.uwaterloo.ca/sites/default/files/documents/2008/2008GaloisSolution.pdf), Q3(c) and Q4(b): sharp x+y+z−40, maximum40 and a legal sequence.
- [2009 Hypatia solutions](https://cemc.uwaterloo.ca/sites/default/files/documents/2009/2009HypatiaSolution.pdf), Q4(b): surface 48+9√3+3√91.


# B21 bounded screening record

2026-12-27, prior to cold cloud reset. Exact source identifiers were compared with full baseline CATALOG.csv (1162 main modules; no exact source subparts), canonical Workbook/Plus 140214 records, miniF2F (492 Lean files), ProofNet (131 Lean files and 99884 JSONL records), Compfiles (683 Lean files), pinned Mathlib (6305 Lean files), entire baseline Lean sources (1216 files, including non-main support). A cloud reset interrupted work; identical screening was rerun on restored pinned corpora. Fresh exact counts and all raw fingerprint hits retained in `screen.log`, all broad hits compared with targets.

Targeted public search queries:
- `Lean formalization "Fryer" "2006" "2006" digit 7 OR "101" "2009" middle digit`
- `Lean theorem "Galois" "2006" reverse "2007" rods "2007" Hypatia tangent circles`
- `Lean formalization "2008 Galois" "Carolyn" OR "three question quiz"`
- `Lean proof "2009 Galois" "EBCD" OR "2009 Hypatia" "CXYZ" OR "2006 Hypatia" "quadrilateral ABCD"`
- `("1426337" OR "10890" "10989" OR "2006 Fryer" OR "2006 Galois") (Lean OR mathlib OR ATLAS OR Trough) formalization`
- `("2007 Galois" OR "2007 Hypatia" OR "2008 Galois") (Lean4 OR formalization OR Pith OR ATLAS OR Trough OR CSLibFrontier)`
- `("2009 Fryer" OR "2009 Galois" OR "2009 Hypatia") (Lean4 OR formalization OR Pith OR ATLAS OR Trough OR CSLibFrontier)`
- `site:github.com Lean "Taxman" divisor game OR "1426337" OR "10989"`
- `"taxman game" "Lean" "theorem" formalization`
- `"A019312" "Lean" OR "mathlib" OR "Pith" OR "Trough"`
- `"Galois2008Q4b" OR "Galois2007Q4c" OR "Hypatia2007Q4c" Lean`
- `"2008 Galois" "quiz" "Lean" formal mathematics`

Search showed ordinary released contest PDFs, unrelated Galois theory/formal-methods history, and generic non-Lean taxman implementations e.g. [bvchess/taxman](https://github.com/bvchess/taxman), [traditional implementation](https://gist.github.com/domspad/dd6d2d38371f6dc640474bf5db45d502). No precise Lean statement (including wanted or sorry) or direct stronger prior coverage identified in searched sources. Corpus false positives reviewed: Workbook instances of cxyz are algebraic monomials, 48353 unrelated trig equation with sqrt91, 17609 polynomial sums, 109323 terminal digit power, 132176 sum-square modulo100; rod-pattern two hits unrelated dice and product questions. Prior same contest-year filenames in baseline refer to different source subparts, verified catalog. Broad digit/rod false positives in other corpora were import strings, unrelated equations, or generic product names. Public coverage is bounded, not proof of universal nonexistence or world first.


# B21 exclusion/scope record

- All ten source subparts differ from B19's existing Fryer2006Q3c, Fryer2007Q4c, Fryer2008Q4c, Fryer2009Q3d, Galois2006Q3c, Galois2009Q4d, Hypatia2006Q3c, Hypatia2007Q2b, Hypatia2008Q4c and Hypatia2009Q3c.
- Galois2006Q4b (1089 digit reversal) was not selected: classical widely published result; Q4c is specific four-digit nondecreasing exact classification, no prior exact Lean found.
- Galois2007Q3b painted cube was not pursued in favor of complete finite-list model for Q4c.
- Fryer2008Q3c shortest folded surface not selected: avoid unproved general unfolding completeness.
- Taxman game ordinary implementations and OEIS A019312 are prior mathematical/computational sources; not claimed original result. Public exact Lean prior search specifically included this game name/sequence alias; non-Lean code not a Lean formalization.

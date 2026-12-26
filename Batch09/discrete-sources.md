# Batch 09 — ten discrete-mathematics / algebraic-number propositions

Prepared 2026-12-26. Source: *Crux Mathematicorum*, educational
problem-solving periodical of the Canadian Mathematical Society (ISSN
1496-4309). These are formalizations of published mathematical exercises;
not ten new discoveries or peer-reviewed research-theorem claims. The
statements are independently restated, no original article text/figures
or third-party Lean proof copied.

| Module | Primary source and alternate provenance | Precise formal result and method |
|---|---|---|
| CruxMA152 | [48(1), p.4, MA152](https://cms.math.ca/wp-content/uploads/2022/01/Wholeissue_48_1.pdf#page=5); [solution 48(6), p.316](https://cms.math.ca/wp-content/uploads/2022/06/Wholeissue_48_6.pdf#page=9), proposer Neculai Stanciu. | Base-ten DEAD×REAR < READ×DEAR whenever D≠R (other distinctness restrictions not needed). Difference is 1000(D−R)², positive. |
| CruxMA153 | [48(1), p.5, French MA153](https://cms.math.ca/wp-content/uploads/2022/01/Wholeissue_48_1.pdf#page=6); [published solution 48(6), p.316](https://cms.math.ca/wp-content/uploads/2022/06/Wholeissue_48_6.pdf#page=9), proposer Roy Barbara. The [2022 Missouri State University problem-solving-group reprint](https://problemsolvinggroup.missouristate.edu/psg%20march%20april%202022.pdf#page=2) also confirms this cube-root version. | For rational a,b,x,y with nonnegative real u,v satisfying u²=a,v²=x, irrational u and u+b=(v+y)³, prove a−b²=(x−y²)³ (hence rational real cube root). Expand to u=t v+s for rational t=x+3y²,s=3xy+y³−b. Squaring makes 2su rational; irrationality forces s=0; polynomial identity finishes. Formal equation corresponds to the French source and published derivation; no unverified claim regarding the English printed radicals. |
| CruxMA154 | [48(1), p.4, MA154](https://cms.math.ca/wp-content/uploads/2022/01/Wholeissue_48_1.pdf#page=5); [solution 48(6), p.317](https://cms.math.ca/wp-content/uploads/2022/06/Wholeissue_48_6.pdf#page=10). Originally 32nd W.J. Blundon Mathematics Contest, 2015 P10. | Each of two bags contains balls labelled 1..9. Independent uniform removal of one from each: remaining sums are 45−a,45−b; difference divisible by4 in 21 of 81 ordered pairs, probability7/27. Kernel finset filter counts; formal sum-erasure identity. |
| CruxMA156 | [48(2), p.61, MA156](https://cms.math.ca/wp-content/uploads/2022/02/Wholeissue_48_2.pdf#page=5); [solution 48(7), p.375](https://cms.math.ca/wp-content/uploads/2022/09/Wholeissue_48_7.pdf#page=9). Earlier *Mathematics Competitions* 25(2), 2012, “Heaven and Earth”, heavenly problem13. | Seventeen nonnegative integer postcard counts with even combined total, any five sum≤25 and any three sum≥14. After relabelling in nondecreasing order, the first three and last five bounds suffice, so entries 1..16 all equal5 and first is 4 or5; even total is84. The Lean theorem uses sorted counts and those two extremal bounds, which are immediate consequences of the source's group assumptions under relabelling. |
| CruxMA159 | [48(2), p.61, MA159](https://cms.math.ca/wp-content/uploads/2022/02/Wholeissue_48_2.pdf#page=5); [solution 48(7), p.377](https://cms.math.ca/wp-content/uploads/2022/09/Wholeissue_48_7.pdf#page=11). Originally *Mathematics Competitions* 34(1), 2021, South African Mathematics Olympiad history, easy proof-type example1c. | A 5×5 unit-cell board with one corner omitted cannot be exactly covered by eight straight 3×1 trominoes. Normalize removed corner by reflection to (0,0). Color by (row+col) mod3. Each horizontally/vertically consecutive tile contains exactly one color0, but board has seven color0 cells; sum incidence over exact cover, contradiction. |
| CruxMA168 | [48(4), p.184, MA168](https://cms.math.ca/wp-content/uploads/2022/01/Wholeissue_48_4-1.pdf#page=4); [solution 48(9), pp.504–505](https://smc.math.ca/wp-content/uploads/2022/11/Wholeissue_48_9.pdf#page=9). Originally Indiana Collegiate Mathematics Competition 2007 P2; Konstantine Zelator also published an ordinary mathematical solution on Academia.edu, April2022. | For natural n, lcm(36,n)=gcd(36,n)+500 iff n=56 (stronger domain including 0). gcd divides 36 and lies 1..36, lcm divisible by36; finite gcd test yields4, gcd·lcm=36n gives56. |
| CruxMA178 | [48(6), p.312, MA178](https://cms.math.ca/wp-content/uploads/2022/06/Wholeissue_48_6.pdf#page=5), proposer Vishak Srikanth; official solutions [49(1), pp.8–11](https://cms.math.ca/publications/crux/issue/?issue=1&volume=49). | No integer triple solves sum of squares of xy±1,xz±1,yz±1=2022². Expansion gives (xy)²+(xz)²+(yz)²=2044239; exhaustive 8³ residue triples in ZMod8 disprove sum≡7. |
| CruxMA186 | [48(8), p.444, MA186](https://cms.math.ca/wp-content/uploads/2022/10/Wholeissue_48_8.pdf#page=4); [solution 49(3), p.122](https://cms.math.ca/wp-content/uploads/2023/03/Wholeissue_49_3.pdf#page=7). Originally Fifth Annual Kansas Collegiate Mathematics Competition 2009 P1. | Any integer sequence beginning 1,3 and satisfying f(n+2)=f(n+1)−f(n) has first2009 terms summing to2. Construct explicit periodic sequence via n mod6, check recurrence and uniqueness by induction on adjacent pair, kernel evaluate finite sum. |
| CruxMA187 | [48(8), p.444, MA187](https://cms.math.ca/wp-content/uploads/2022/10/Wholeissue_48_8.pdf#page=4); [solution 49(3), p.123](https://cms.math.ca/wp-content/uploads/2023/03/Wholeissue_49_3.pdf#page=8). Originally 35th University of Alabama High School Mathematics Tournament Team Competition 2016 P11. | Uniform unordered triple from 4×4 grid has collinearity probability11/140. Enumerate increasing triples of row-major point indices, check determinant criterion; 44 collinear of 560 triples, exact kernel count and rational quotient. |
| CruxMA188 | [48(8), p.444, MA188](https://cms.math.ca/wp-content/uploads/2022/10/Wholeissue_48_8.pdf#page=4); [solution 49(3), p.124](https://cms.math.ca/wp-content/uploads/2023/03/Wholeissue_49_3.pdf#page=9). Originally 36th University of Alabama High School Mathematics Tournament Team Competition 2017 P12. | For positive integer counts s,g,c, simultaneous price equations 100s+200g+400c=4700 and 135s+265g+309c=5155 hold iff (13,7,5). Integer linear arithmetic plus verified witness. |

## Prior-art screen, 2026-12-26

Baseline main a73c6d6451d343eb6b4be6bb3eac1392b04b8989 (442 main modules).
No accepted identifier repeated. Local pinned mathlib (including Archive),
miniF2F, ProofNet, CompFiles, full Lean Workbook/Plus 140,214 entries
checked for natural-language statements, exact formula fingerprints and
unfinished declarations. Reviewer independently checked source fidelity
and normalized statements. Candidate regex terms included DEAD/REAR/READ/DEAR,
Roy Barbara/cube root/irrational/a−b² and x−y² identity, bags1..9 and
multiple4, 17 children/postcards/25/14, 5×5 corner and straight tromino,
lcm36/gcd36/500, 2022² and xy±1, sequence1,3,2,−1 and 2009, 4×4 grid
collinear triple, 4700/5155 and 135/265/309. A broad MA168 hit
Workbook25006 concerned coprimality to3600 in intervals, not gcd/lcm
equation. CompFiles USA2021P3 is an L-tromino stone placement and removal
game, not straight-tromino tiling of missing-corner grid. Previously
published Integers2026A44Local treats base-variable length5 repunit,
not these accepted claims.

Public indexed searches paired Crux identifiers and original competition
names/years/problem numbers in the table with Lean, theorem, formalization,
GitHub; exact mathematical phrases, Trough/ATLAS, Pith/Formal Papers.
Results included primary articles, alternate ordinary mathematical
solutions, unrelated public Lean items, but no precise accepted statement
including unproved/sorry/wanted declarations. Finite, bounded search;
not proof of global priority or absence from all public/private repositories.

## Verification and exclusions

Lean 4.19.0; mathlib c44e0c8ee63ca166450922a373c7409c5d26b00b.
All ten files individually passed
`lake env lean -DwarningAsError=true <absolute-file>`.
The ten corresponding actual successful logs contain axiom audits
only within propext, Classical.choice and Quot.sound. No admitted proofs,
custom global axioms, or native_decide. Finite evaluations use kernel
reduction. [verification and SHA-256 records](VERIFICATION.txt) lists accepted sources. Failed intermediate audit
logs are kept separately in debugging/ and must not be published as
successful results.

Two screened and strictly verified but not counted reserve candidates:
MA176, [48(6) p.312](https://cms.math.ca/wp-content/uploads/2022/06/Wholeissue_48_6.pdf#page=5),
even-length decimal repunits not squares, proposer Rikio Ichishima and
Francesca Muntaner-Batle; ordinary prior textbook and forum statements
cover the stronger all-length≥2 theorem, no exact Lean result located.
MA182, [48(7) pp.372–373](https://cms.math.ca/wp-content/uploads/2022/09/Wholeissue_48_7.pdf#page=7),
[49(2) p.65 solution](https://cms.math.ca/wp-content/uploads/2023/03/Wholeissue_49_2.pdf#page=7),
original 2015 PRISM P20, logically identifies the late triplet as Dara.
They were retained as reserves, not reported as part of these ten, to
prioritize deeper algebraic and combinatorial results.

No newly confirmed publication erratum is claimed here: inconsistent
web extraction of radicals for MA153 was resolved by using the French
statement and published derivation, rather than asserting a visually
unverified English typography error.

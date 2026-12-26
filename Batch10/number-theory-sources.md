# Batch10 contest number theory and algebra

Ten accepted exact mathematical targets, checked against baseline 502 full modules at 8be4607 and bounded public corpora 2026-12-26. No exact publicly located prior Lean declaration, including unfinished statements; no global priority claim.

| Module | Official source | Complete target and independent method |
|---|---|---|
| CSMC2020B1d | [2020 CSMC B1(d)](https://cemc.uwaterloo.ca/sites/default/files/documents/2024/2020CSMC.html) | Integers d for which y=dx+4 and y=2dx+2 meet at integral coordinates. Exactly d=−2,−1,1,2. Reduce to dx=2, classify factors and explicit point witnesses. Former Batch09 reserve, not counted/published, re-screened. |
| CSMC2018B2c | [2018 CSMC B2(c)](https://cemc.uwaterloo.ca/sites/default/files/documents/2018/2018CSMC.html) | Count positive integer ordered pairs (y,z) with 1/y−1/z=1/12. Exactly seven: (3,4),(4,6),(6,12),(8,24),(9,36),(10,60),(11,132). Clear positive denominators, bound y<12, classify every value and verify witnesses. |
| CSMC2018B2d | [2018 CSMC B2(d)](https://cemc.uwaterloo.ca/sites/default/files/documents/2018/2018CSMC.html) | For each prime p exhibit two distinct positive integer pairs (r,s) satisfying 1/r−1/s=1/p². Construct (p²−1,p²(p²−1)) and (p²−p,p(p²−p)); prove positivity, pair distinction and both rational equations. This is a separate general quantified target from the fixed-denominator classification in preceding subpart. |
| BMO1993R1Q1 | [BMO Round1, 13 Jan 1993, Q1](https://bmos.ukmt.org.uk/home/bmo1-1993.pdf#page=1) | Find six-digit square whose last three digits equal first three digits plus1. Stronger full classification 183184,328329,528529,715716; square roots 428,573,727,846. Bound root 317..999 and exact kernel check; provides actual witnesses. |
| BMO1994R1Q1 | [BMO Round1, 19 Jan 1994, Q1](https://bmos.ukmt.org.uk/home/bmo1-1994.pdf#page=1) | For the sum of three digits, three pairwise products and triple product f(n), n/f(n) for n=625 is5; all three-digit n with n/f(n)=1 are precisely those ending in99. Digit expression computed exactly, all n=100..999 checked in kernel. |
| BMO1995R1Q1 | [BMO Round1, 18 Jan 1995, Q1](https://bmos.ukmt.org.uk/home/bmo1-1995.pdf#page=1) | Least positive square root yielding suffix444 is38. All roots modulo1000 are 38,462,538,962; suffix4444 impossible. Kernel checks residue classes and transfers under modular equality; mod16 rules out suffix4444. |
| BMO1996R1Q1 | [BMO Round1, 17 Jan 1996, Q1](https://bmos.ukmt.org.uk/home/bmo1-1996.pdf#page=1) | Four-digit square pairs (M,N) with exactly two matching decimal digits and other two M digits one greater than N. Exactly (2025,1024),(2601,1600),(2601,2500),(3600,2500),(5625,4624). Bound square roots to32..99 and classify digit predicates. |
| BMO1996R1Q4 | [BMO Round1, 17 Jan 1996, Q4](https://bmos.ukmt.org.uk/home/bmo1-1996.pdf#page=1) | q(n)=floor(n/floor√n), positive integers. q(n)>q(n+1) iff n+1=k² for an integer k>1. If sqrt unchanged quotient is monotone; one increment only occurs exactly at square boundary; explicit quotients give drop. PDF image checked for nested floor. |
| BMO1997R1Q1 | [BMO Round1, 15 Jan 1997, Q1](https://bmos.ukmt.org.uk/home/bmo1-1997.pdf#page=1) | Four-digit N not ending0, R(N) reversed. R(N)=4N+3 iff N=1997. Decode digits with natural division/mod, bound and solve independent linear digit equation, then check actual witness. |
| BMO1997R1Q3 | [BMO Round1, 15 Jan 1997, Q3](https://bmos.ukmt.org.uk/home/bmo1-1997.pdf#page=1) | Exact ways to pay 1997 in denominations1,10,100,1000. Exactly 2650. Finite triples of higher denomination counts with sum≤1997; prove iff unique unit-coin count fills remainder, then exact count in kernel. |

## Public screen
Queries made 2026-12-26:
- "2020 CSMC" "dx+4" "2dx+2" Lean GitHub
- "British Mathematical Olympiad" "3275" "5723" Lean theorem
- "British Mathematical Olympiad" "1997" "Pippin" Lean GitHub
- "British Mathematical Olympiad" "3600" "2500" square Lean
- "British Mathematical Olympiad" "q(n)" "q(n+1)" "sqrt" Lean 1996
- "British Mathematical Olympiad" "three 4" "four 4" Lean 1995
- "British Mathematical Olympiad" "625" "f(n)" "three digit" Lean
- "British Mathematical Olympiad" "six-digit" "last three" "perfect square" Lean GitHub 1993
- "1994" "BMO" "625" Lean theorem digit
- "183184" "328329" Lean GitHub
- "CSMC" "2018" "1/12" "pairs" Lean formalization
- "CSMC" "2018" "prime number" "1/p^2" Lean GitHub
- "British Mathematical Olympiad" "1998" "19" "98" Lean (excluded)
- "British Mathematical Olympiad" "a1997" "sequence" Lean formalization (excluded)
- "British Mathematical Olympiad" "f(1)" "1996" "n^2" Lean (excluded)
- "British Mathematical Olympiad" "x^2y" "y^2x" "maximum" 1995 Lean (excluded)
- "CSMC" "2016" "2a_n-1" "sqrt" Lean theorem (excluded)
- site:trough.jackmccarthy.org/roadmap/atlas ("British Mathematical Olympiad" OR "Canadian Senior Mathematics Contest")
- site:github.com/facebookresearch/atlas-lean ("BMO" OR "CSMC")
- site:pith.science ("British Mathematical Olympiad" OR "Canadian Senior Mathematics Contest") Lean
- "British Mathematical Olympiad" "Formal Papers" Lean

Results ordinary official exams, informal math solutions/books and unrelated proof materials; no exact accepted Lean declaration. UKMT official date labels (not third-party academic-year names) determine module names.

## Fixed corpus
number-screen.py and number-screen-counts.txt contain normalized formula fingerprints and passages searched across full 140214 canonical Workbook+Plus natural-language and Lean statements (revision 4db66c03298bb5a20b5b1e1923d8f42051a4851f, SHA256 577430f83caf094f1d9b99c9a3d18d92130fa21e74939d1b528b39c1927a7b0c), pinned Mathlib c44e0c8, fixed miniF2F/ProofNet/Compfiles, 502-module historical baseline checkout. Independent reviewer did separate corpus and public queries. Incidental BMO1995Q1 hit Plus44444 reflects theorem label rather than suffix4444 (unrelated square). 
Excluded / not counted:
- BMO1998R1Q2 exact Workbook23974.
- BMO1997R1Q2 exact Workbook31827, Plus14958/43551/82141, even if formal versions incorrect.
- BMO1996R1Q2 exact Plus1766.
- BMO1995R1Q3 prior natural direct upper bound to1/4 Workbook56849; source partial already located, conservatively excluded.
- CSMC2016B3b related conjugate expansions Workbook42001, Plus58032, exact same floor expression with nondivisibility target Plus23589; conservative exclusion.
- CSMC2018A6 exact Workbook52560; unused.
- CSMC2017B3b optional uncounted reserve, not a main module.

## Verification
Pinned Lean4.19+Mathlib, each exact submitted file strictly compiled and dependencies axiom-checked with `lake env lean -DwarningAsError=true`. See VERIFICATION.txt for the independent strict logs and SHA-256 records. No sorry/native_decide/custom global axioms. No verified original-source errors in this contest tranche.

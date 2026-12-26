# Batch08 contest number theory and algebra

Ten accepted contest problems, selected after checking the main repository at 20ab066eb943d9f02041762ab735950d4c841fd0 (382 prior main modules). Searches conducted 2026-12-26. Exact Lean statements, including unfinished and malformed declarations paired with the same source target, disqualify candidates; no assertion of global first formalization.

| Module | Primary source | Complete mathematical target and strategy |
|---|---|---|
| Euclid2025Q7b | [2025 Euclid Contest Q7(b), CEMC](https://cemc.uwaterloo.ca/sites/default/files/documents/2025/2025EuclidContest.html) | Solve two real equations x²−8xy+16y²=0 and (log₁₀x+log₁₀y)²=4 (positive x,y). Exactly (20,5),(1/5,1/20). Log product identity then exact quadratic reasoning. Reserve from Batch07 not previously included; re-screened. More source details in [Euclid2025Q7b_SOURCE.md](Euclid2025Q7b_SOURCE.md). |
| BMO2002R1Q1 | [BMO Round 1, 11 Dec 2002, Q1](https://bmos.ukmt.org.uk/home/bmo1-2003.pdf#page=1) | Determine digits a,b,c,d in specified 34! decimal template: a=2,b=0,c=0,d=3. Encode the place values as an exact polynomial in the four digits, kernel factorial calculation, prove unique by bounded integer arithmetic. |
| BMO2004R1Q1 | [BMO Round 1, 1 Dec 2004, Q1](https://bmos.ukmt.org.uk/home/bmo1-2005.pdf#page=1) | Positive integer n and whole-pound balances p,j enabling transactions p+3=n(j−3), j+n=3(p−n), with sufficient balances p≥n,j≥3. Exactly n=1,2,3,7. Factor to (3n−1)(3j−13)=40, bound positive factors, finite classification with witnesses. |
| BMO2005R1Q1 | [BMO Round 1, 30 Nov 2005, Q1](https://bmos.ukmt.org.uk/home/bmo1-2006.pdf#page=1) | n>6 with prime n−1 and n+1 implies 720 divides n²(n²+16); converse false. Prime divisibility excludes residues mod2,3,5; kernel checks all residue classes mod720 and transfers using modular arithmetic. Counterexample n=48. |
| BMO2006R1Q1 | [BMO Round 1, 1 Dec 2006, Q1](https://bmos.ukmt.org.uk/home/bmo1-2007.pdf#page=1) | Find four different primes less than100 dividing 3^32−2^32. Exhibit 5,13,17,97, checking primality and exact divisibility in kernel. PDF image inspected to ensure correct superscript. |
| Euclid2025Q5b | [2025 Euclid Contest Q5(b), CEMC](https://cemc.uwaterloo.ca/sites/default/files/documents/2025/2025EuclidContest.html) | All cosine values when 2−2cosθ, 1+sinθ, 2+2cosθ occur successively in a geometric progression: 0 and ±2√2/3. Derive sine=1 or−1/3 by geometric-product identity, show sufficient nonzero ratio and construct actual angles. Exact screening and independent strict verification are recorded in Euclid2025Q5b_SOURCE.md. |
| BMO2007R2Q2 | [BMO Round 2, 30 Jan 2007, Q2](https://bmos.ukmt.org.uk/home/bmo2-2007.pdf#page=1) | Infinitely many positive integer pairs (m,n) for which (m+1)/n+(n+1)/m is a positive integer. Stronger unbounded family with quotient3 via Vieta jump (m,n)→(n,3n−m−1), starting (2,3), verifies all equations over rationals. |
| BMO2008R2Q4 | [BMO Round 2, 31 Jan 2008, Q4](https://bmos.ukmt.org.uk/home/bmo2-2008.pdf#page=1) | Infinitely many pairs of distinct positive x,y with x³+y² dividing x²+y³. For t=bound+2 let x=t⁵−t²−1, y=tx; quotient t³−1 verified algebraically. x unbounded, hence infinitely many distinct pairs. |
| BMO2009R1Q1 | [BMO Round 1, 3 Dec 2009, Q1](https://bmos.ukmt.org.uk/home/bmo1-2010.pdf#page=1) | Classify integer x,y,z with x²+y²+z²=2(yz+1) and sum4018. x=1 and {y,z}={2008,2009} or x=−1 and {y,z}={2009,2010}. Complete square x²+(y−z)²=2, handle bounded cases. |
| BMO2009R1Q6 | [BMO Round 1, 3 Dec 2009, Q6](https://bmos.ukmt.org.uk/home/bmo1-2010.pdf#page=1) | Integer coordinate pair is uniquely determined by distinct values x²+y and x+y². Compare arbitrary other pair (u,v); if x≠u, factor differences to (x+u)(y+v)=1 and force the two known values equal. |

## Public exact search
- "British Mathematical Olympiad" "4018" "yz" Lean GitHub
- "British Mathematical Olympiad" "x^2+y" "x+y^2" "treasure" Lean
- "British Mathematical Olympiad" "(x+1)yz" "12" "4" Lean theorem (excluded)
- "British Mathematical Olympiad" "x+y-z=12" "x^2" Lean theorem GitHub
- "British Mathematical Olympiad" Paul Jenny "3 times" Lean GitHub
- "British Mathematical Olympiad" "ab+c+d" "bc+d+a" Lean formal proof (excluded)
- "British Mathematical Olympiad" "295232799" Lean GitHub factorial
- "British Mathematical Olympiad" "3^32" "2^32" prime Lean
- "British Mathematical Olympiad" "720" "n^2+16" Lean theorem
- "2025 Euclid" "7(b)" "log" Lean GitHub; additional searches in Euclid2025Q7b_SOURCE.md.
- "BMO 2008 round 2 problem 4 x^2+y^3 infinitely many solution x^3+y^2"
- "BMO 2007 round 2 problem 2 (m+1)/n (n+1)/m infinitely many solution"
- "BMO 2007 round 2 m+1 n+1 infinitely many Lean proof"
- site:trough.jackmccarthy.org/roadmap/atlas "British Mathematical Olympiad"
- site:github.com/facebookresearch/atlas-lean "British Mathematical Olympiad"
- site:pith.science "British Mathematical Olympiad" Lean
- "British Mathematical Olympiad" "Formal Papers" Lean

Returned ordinary contest papers/solutions, reprints, unrelated formalizations and non-Lean datasets. The 34! digit question appears in a natural-language Hugging Face dataset and ordinary MSE solutions, neither constituting Lean declarations. No exact accepted public Lean statement located in returned results.

## Local screening
[number-screen.py](number-screen.py) and [number-screen-counts.txt](number-screen-counts.txt) record exact formula fingerprints and hit identifiers (source excerpts omitted) across canonical Lean Workbook + Plus full 140214 natural-language/formal statements (dataset revision 4db66c03298bb5a20b5b1e1923d8f42051a4851f; SHA256 577430f83caf094f1d9b99c9a3d18d92130fa21e74939d1b528b39c1927a7b0c), Mathlib c44e0c8ee63ca166450922a373c7409c5d26b00b, miniF2F 5746b7d, ProofNet 509ad79, Compfiles 3bea83d, and prior baseline 20ab066. Independent reviewer targeted entire canonical corpus and public search. BMO2009R1Q1 broad hits matched unrelated numbers/index text; BMO2008R2Q4 matched unrelated inequalities with similar binomials; BMO2005R1Q1 prior repository hit was a different SwissMO divisibility theorem with divisor720; no exact matches for selected ten.

Excluded:
- BMO2007R1Q2 screened negative but not counted: proof compilation stalled despite several rewrites. Stored unverified outside accepted set; replaced by independently checked Euclid2025Q5b.
- BMO2006R1Q5 screened exact Workbook 5281,23271,27793,47066,47524,48548 and Plus24882,40167,40176,46652,47740,54808,73008; rejected as fallback.
- BMO2008R1Q2 exact source and declarations Lean Workbook 8508, Plus 76232 and 79421 (raw indices 8508,133553,136742); even inconsistent answer declarations suffice to exclude.
- BMO2003R1Q1 exact source and declarations Lean Workbook Plus 70866,75188 (raw indices 128187,132509).
- Backup BMO2008R1Q4 exact Workbook raw58824; backup BMO2004R1Q5 raw1525,7222,59172,87610; not counted or implemented.
- Euclid2025Q7b re-screened against newest 382-main-module baseline and full corpus, no exact found; earlier reserve not counted.

## Verification
Independent strict compilation on pinned Lean 4.19 and Mathlib for each file; theorem axioms standard only, no sorry/native_decide/custom global axiom. See [verification and SHA-256 records](VERIFICATION.txt). No confirmed error in original contest sources in this tranche.

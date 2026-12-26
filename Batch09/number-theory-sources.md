# Batch09 contest number theory and algebra

Ten accepted mathematical contest targets, screened against 442-module prior main baseline a73c6d6451d343eb6b4be6bb3eac1392b04b8989 and public proof corpora on 2026-12-26. No exact publicly located Lean declaration after bounded search, including unfinished statements; no global priority claim.

| Module | Official source | Statement and independently formalized method |
|---|---|---|
| BMO2003R1Q4 | [BMO Round1, 3 Dec 2003, Q4](https://bmos.ukmt.org.uk/home/bmo1-2004.pdf#page=1) | Exactly 504 subsets of 1..10 contain no three consecutive positive integers. Kernel computes full finite powerset filtered by forbidden triples; membership theorem connects precisely to the source predicate. Batch08 reserve, not previously counted or published, re-screened against Batch09. See [BMO2003R1Q4_SOURCE.md](BMO2003R1Q4_SOURCE.md). |
| BMO2001DecR1Q1 | [BMO Round1, 5 Dec 2001, Q1](https://bmos.ukmt.org.uk/home/bmo1-2002.pdf#page=1) | Positive integer m,n with n odd and 1/m+4/n=1/12: exactly (588,49),(204,51),(76,57). Multiply denominators, factor (m−12)(n−48)=576, enumerate positive odd divisors in bounded kernel certificate. |
| BMO2001JanR1Q1 | [BMO Round1, 17 Jan 2001, Q1](https://bmos.ukmt.org.uk/home/bmo1-2001.pdf#page=1) | Two-digit N with decimal digit sum of 10^N−N divisible by170 iff N=20,39,58,77,96. Define structural fuel digit extraction, prove it equals exact Mathlib Nat.digits sum when fuel sufficient, then verify all two-digit N in kernel. PDF image checked to confirm exponent N. |
| BMO2001JanR1Q4 | [BMO Round1, 17 Jan 2001, Q4](https://bmos.ukmt.org.uk/home/bmo1-2001.pdf#page=1) | a_n=n+nearestInt(√n) (ties up), smallest positive k for 2001 consecutive terms a_k through a_(k+2000) is 1,001,001. Nearest rounding r=(floor√(4n)+1)/2 is characterized by r²+1≤n+r and n≤r²+r, r>0. Prove exact equivalence of original consecutive condition to a single rounded value across all indices; interval constraints force r≥1001, and first admissible k attained. |
| BMO2000R1Q4 | [BMO Round1, 12 Jan 2000, Q4](https://bmos.ukmt.org.uk/home/bmo1-2000.pdf#page=1) | a_0=1, a_n=k*n+(-1)^n a_(n−1), positive integer k>1. Term2000 occurs iff k=3,23,87,667,2001. Verify exact residue-class closed form for original recurrence and classify divisors of2001=3·23·29 by prime factor decomposition. PDF image checked: k*n, not k^n. |
| BMO1999R1Q1 | [BMO Round1, 13 Jan 1999, Q1](https://bmos.ukmt.org.uk/home/bmo1-1999.pdf#page=1) | Ordered distinct ages 2..16; last-year square of oldest equals three other squares, next-year squares of oldest plus youngest equal two others. Exactly (3,6,15,16) and (3,7,10,12), hence not unique. Subtract equations to derive d=b+c−(a²+1)/2 and a≤5, then exact finite classification. |
| BMO1999R1Q3 | [BMO Round1, 13 Jan 1999, Q3](https://bmos.ukmt.org.uk/home/bmo1-1999.pdf#page=1) | Exhibit positive constant c for which xy²−y²−x+y=c has precisely three positive integer solutions. c=10, exactly (1,11),(2,3),(4,2); factor (y−1)(x(y+1)−y)=10, bound y≤11, classify all. |
| CSMC2019B2c | [2019 Canadian Senior Mathematics Contest B2(c)](https://cemc.uwaterloo.ca/sites/default/files/documents/2019/2019CSMC.html) ([official solutions](https://cemc.uwaterloo.ca/sites/default/files/documents/2019/2019CSMCSolution.html)) | Positive geometric a,b,c,d with a≠b and reciprocal AP 1/a,1/b,1/d: exactly b/a=(1+√5)/2. Define admissibility by actual four positive terms and common ratio, reduce to cubic (r−1)(r²−r−1)=0 and prove both directions. |
| CSMC2020A5 | [2020 Canadian Senior Mathematics Contest A5](https://cemc.uwaterloo.ca/sites/default/files/documents/2024/2020CSMC.html) | Real x,y with 3sin x+4cos y=5 and 4sin y+3cos x=2: sin(x+y)=1/6. Square and add the two equations, use trigonometric sum and square identities. |
| CSMC2021B3 | [2021 Canadian Senior Mathematics Contest B3, all three subparts](https://cemc.uwaterloo.ca/sites/default/files/documents/2021/2021CSMC.html) | Real f,g satisfying sine/cosine-like addition rules with f(a)≠0 for some a. All requested results: f(0)=0,g(0)=1; for h=f²+g², h(5)h(−5)=1; if f,g globally bounded by10, h(2021)=1. Derive h multiplicativity, integer-multiple powers and use Archimedean unbounded powers to exclude h>1, then inverse relation. |

## Public exact queries
- "British Mathematical Olympiad" "1/m" "4/n" "1/12" Lean
- "British Mathematical Olympiad" "10^N" "170" Lean theorem
- "British Mathematical Olympiad" "nearest integer" "2001 consecutive" Lean GitHub
- "British Mathematical Olympiad" "2000" "term" "(-1)^n" Lean sequence
- "British Mathematical Olympiad" "xy^2" "y^2" "three solutions" Lean
- "British Mathematical Olympiad" "oldest" "youngest" "16" Lean theorem
- "wicked subsets" "three consecutive" Lean BMO
- "CSMC" "Payneful" Lean GitHub
- "CSMC" "3sin" "4cos" "2020" Lean
- "2019 CSMC" "geometric sequence" "arithmetic sequence" "b/a" Lean
- "Canadian Senior Mathematics Contest" "golden ratio" "geometric sequence" Lean formalization GitHub
- "CSMC2019B2c" Lean
- "1/a" "1/b" "1/d" "geometric" Lean theorem
- site:trough.jackmccarthy.org/roadmap/atlas ("British Mathematical Olympiad" OR "Canadian Senior Mathematics Contest")
- site:github.com/facebookresearch/atlas-lean ("BMO" OR "CSMC")
- site:pith.science ("British Mathematical Olympiad" OR "Canadian Senior Mathematics Contest") Lean
- "British Mathematical Olympiad" "Formal Papers" Lean

Public search results are original exams, official solutions, informal solution sites, generic algebra and unrelated proof work. No exact accepted Lean formulation located. BMO2000R1Q4 ordinary TeX solutions appear in a GitHub repo, but no verified Lean declaration located.

## Local complete canonical and historical corpus screening
[number-screen.py](number-screen.py), [number-screen-counts.txt](number-screen-counts.txt) record normalized formula fingerprints applied to canonical Lean Workbook+Plus full 140214 rows (revision 4db66c03298bb5a20b5b1e1923d8f42051a4851f, SHA256 577430f83caf094f1d9b99c9a3d18d92130fa21e74939d1b528b39c1927a7b0c), pinned Mathlib c44e0c8, miniF2F 5746b7d, ProofNet 509ad79, Compfiles 3bea83d and 442 prior main modules a73c6d6. Rechecked restored wicked reserve, previously screened broader corpus. Independent reviewer performed alternate targeted full-corpus and public web checks. All accepted exact targets no precise matches.

Excluded / not counted:
- BMO2000R1Q2 exact Workbook13543.
- BMO2001DecR1Q5 same functional equation and strictly increasing positive range, Workbook31582 subsumes original nonnegative-range case after trivial positivity; exclude.
- BMO2001DecR1Q3 exact natural source with partial or flawed declarations Workbook51205, Plus2809,6301,8726 (raw indices51205,60130,63622,66047); excluded even if formal versions solve only part.
- CSMC2020A6 shared monotone self-similarity hypotheses already formalized in Workbook19858,24989, Plus27512,69840,78631 for other fixed rational targets. No exact f(6/7) found but conservatively excluded owing same underlying recursion rather than claim numerical variant novelty.
- CSMC2020B1d potential backup not selected.

## Independent strict verification
Each accepted file compiled under Lean4.19+Mathlib pinned, using `lake env lean -DwarningAsError=true`. Individual logs, standard axiom audits and hashes in [VERIFICATION.txt](VERIFICATION.txt). No sorry/native_decide/custom global axiom. No confirmed original-source error in these contest papers.

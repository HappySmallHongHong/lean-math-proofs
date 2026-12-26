# Batch06 — contest number theory & algebra

Search date 2026-12-26. No exact publicly located Lean statement (including unproved) after bounded search; not a claim of global priority. Baseline repository 262 modules, main 5b6d3b7. Mathematical statements restated rather than reproducing contest prose.

| Module | Official source | Mathematical statement and method |
|---|---|---|
| BMO2018R1Q3 | [BMO Round 1, 30 Nov 2018, Q3](https://bmos.ukmt.org.uk/home/bmo1-2019.pdf#page=2) | All common integer products x(x+9)=y(y+6) are −8, 0, 112. Difference-of-squares factorization yields bounded integer factors, exhaustive kernel-certified classification. |
| BMO2019R1Q1 | [BMO Round 1, 29 Nov 2019, Q1](https://bmos.ukmt.org.uk/home/bmo1-2020.pdf#page=2) | Exhibit three primes p<200 such that p+2,p+6,p+8,p+12 prime; exactly q=5 also has q+14 prime. Explicit witnesses 5,11,101; residues mod 5 exhaust all classes. |
| BMO2019R1Q2 | [BMO Round 1, 29 Nov 2019, Q2](https://bmos.ukmt.org.uk/home/bmo1-2020.pdf#page=2) | Integer recurrence 4a_(n+1)²−4a_n a_(n+1)+a_n²−1=0 has possible initial terms precisely odd integers. Factor linear terms; choose odd successor by residue mod 4, construct infinite sequence. |
| BMO2020R1Q1 | [BMO Round 1, 26 Nov 2020, section A Q1](https://bmos.ukmt.org.uk/home/bmo1-2021.pdf#page=2) | Alternating operations of doubling then subtracting 45, starting a between −100 and 100. Return to a iff a=0,30,42,45; use closed form and verify recurrence, then bound possible powers. |
| BMO2021R1Q1 | [BMO Round 1, 2 Dec 2021, Q1](https://bmos.ukmt.org.uk/home/bmo1-2022.pdf#page=2) | Give three different even n<400 with at least six representations each by consecutive positive odd terms. Construct 240,288,336 with injective six start-length pairs; prove sum formula. |
| BMO2025R1Q1 | [BMO Round 1, 19 Nov 2025, Q1](https://bmos.ukmt.org.uk/home/bmo1-2026.pdf#page=2) | For every prime p and positive n, express p^n as sum of three strictly ascending positive integers a,b,c with a∣b and b∣c iff p^n≥7 and p^n≠8. Odd prime powers via 1+2+2k; even prime powers via scaled 1+3+12. |
| CSMC2023A5 | [2023 Canadian Senior Mathematics Contest, A5](https://cemc.uwaterloo.ca/sites/default/files/documents/2023/2023CSMC.html) | Integer solution pairs (r,p) of r²−r(p+6)+p²+5p+6=0. Complete square bounds and finite cases. |
| CSMC2024B2b | [2024 Canadian Senior Mathematics Contest, B2(b)](https://cemc.uwaterloo.ca/sites/default/files/documents/2025/2024CSMC.html) | If x²+mx+p has two distinct positive real roots, so does x²−(m²−2p)x+p². Square the two roots after deriving their sum/product. |
| CSMC2024B2c | [2024 Canadian Senior Mathematics Contest, B2(c)](https://cemc.uwaterloo.ca/sites/default/files/documents/2025/2024CSMC.html) | Start coefficients (−6,10,−5); iterate (A,B,C)→(2B−A²,B²−2AC,−C²). f_100 has three distinct positive real roots. Factor f_1, derive coefficients from evaluation at 0,±1, and square roots at each step by induction. Zero-based index 99 corresponds to original 100. |
| CSMC2022B2b | [2022 Canadian Senior Mathematics Contest, B2(b)](https://cemc.uwaterloo.ca/sites/default/files/documents/2022/2022CSMC.html) | For each positive integer m the difference between (m+1/2)²+(m+1/2) and nearest integer square is exactly 1/4, attained at (m+1)². Expand and use integrality, verifying all integer squares are at least that far. |

## Exact public query record
- "British Mathematical Olympiad" "differ by 9" "differ by 6" Lean theorem GitHub
- "British Mathematical Olympiad" "2019" "p + 12" "q + 14" Lean formalization
- "British Mathematical Olympiad" "2019" "4a" sequence relation "Lean" GitHub
- "British Mathematical Olympiad" "2020" Alice Bob "45" Lean GitHub
- "British Mathematical Olympiad" "2021" "six different ways" "odd numbers" Lean GitHub
- "CSMC" "2023" "p+6" "5p" Lean theorem GitHub
- "CSMC" "2024" "m^2-2p" roots Lean theorem GitHub
- "CSMC" "2024" "distinct positive real roots" "100" Lean formalization GitHub
- "CSMC" "2022" "nearest perfect square" Lean GitHub
- "British Mathematical Olympiad" "2025" "sum of a ramp" Lean theorem GitHub
- site:trough.jackmccarthy.org/roadmap/atlas ("British Mathematical Olympiad" OR "Canadian Senior Mathematics Contest")
- site:github.com/facebookresearch/atlas-lean ("BMO" OR "CSMC")

Search returned official contest papers, marking solutions and ordinary reprints, unrelated formalization projects. Independent reviewer noted BMO2019R1Q1 second half already formalized in **Mizar** NUMBER12:44 [source](https://mizar.uwb.edu.pl/version/current/html/number12.html), but no Lean translation or exact Lean declaration was located. This is a disclosure, not a claim that the mathematics was previously unformalized in all proof systems.

## Local corpus
`novelty_scan.py` and `novelty_scan_raw.txt` record exact normalized fingerprints and candidate hits on Mathlib (c44e0c8), prior 262-module repository (5b6d3b7), miniF2F (5746b7d), ProofNet (509ad79), compfiles (3bea83d), and 140214 canonical Lean Workbook + Plus natural-language and formal statements (dataset revision 4db66c03298bb5a20b5b1e1923d8f42051a4851f). All candidates had zero exact hits; CSMC2024B2c five broad hits were unrelated sequence recurrences rather than the stated cubic transformations. Prior candidate BMO2019R1Q6 was excluded because Workbook Plus 5663 contains exact source natural statement, even though formal version malformed. Excluded file is outside deliverables.

No errors confirmed in these original sources. Separate journal-paper error investigation is outside this tranche.

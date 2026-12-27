# Batch 17 — competition algebra and number problems

Primary sources are Canadian Mathematical Society official solution PDFs, checked directly with `pdftotext -layout`; all Lean formulations and arguments are independently written. Physical PDF page numbers below account for cover pages. Distinct complete named subparts only; no claim to cover C4(c) in the C4(a,b) module.

| Module | Official source | Scope and proof |
|---|---|---|
| COMC2017C1 | [official 2017, p.11 (PDF p.12)](https://cms.math.ca/wp-content/uploads/2024/06/comc2017-official-solutions-en.pdf#page=12) | All a–c. Decimal digit sum plus digit count P, P(2017)=14; positive n with P(n)=4 exactly 3,11,20,100; explicit witness 999999 for gap >50. Recursive digits lemma, lower bound and exhaustive digit-length cases. |
| COMC2021B2 | [official 2021, p.3 (PDF p.4)](https://cms.math.ca/wp-content/uploads/2024/06/comc2021-official-solutions-en.pdf#page=4) | Actual integer polynomials, weighted coefficients 1..2021 times alternating -1,+1,...; coefficient of x^2021 = −1011, through symbolic convolution and general induction. |
| COMC2021C2 | [official 2021, pp.8–10 (PDF pp.9–11)](https://cms.math.ca/wp-content/uploads/2024/06/comc2021-official-solutions-en.pdf#page=9) | All a–c. Real grid with entries in [−1,1] and adjacent 2x2 sums zero; 6x6 total0, 3x3 two diagonal identities, 7x7 total ≤7 via exact alternating-diagonal identity, achieved by alternating constant columns. |
| COMC2022A2 | [official 2022, p.2](https://cms.math.ca/wp-content/uploads/2023/01/COMC2022-official-solutions-en.pdf#page=2) | Six-digit decimal palindrome (a,b,c,c,b,a) divisible by12; explicit minimum 210012. Exact digit bounds and mod4 lower bound, plus witness satisfying 12-divisibility. |
| COMC2022B1 | [official 2022, p.4](https://cms.math.ca/wp-content/uploads/2023/01/COMC2022-official-solutions-en.pdf#page=4) | Full integer solution intervals for floor(x/3)=±102. Largest 308, smallest −306, difference614; general signed k exact interval and attained upper bound. |
| COMC2022B4 | [official 2022, p.7](https://cms.math.ca/wp-content/uploads/2023/01/COMC2022-official-solutions-en.pdf#page=7) | Rational a/(1011−a) is even integer iff a=0,674,1008,1010,1012,1014,1348,2022. Explicit nonzero denominator and equivalence to integer cross product; factorization 1011=3×337 and positive prime divisors. |
| COMC2022C1 | [official 2022, p.8](https://cms.math.ca/wp-content/uploads/2023/01/COMC2022-official-solutions-en.pdf#page=8) | All a–c. Real roots modeled exactly. x²+ax+1 has no real roots iff integer a∈{-1,0,1}; x²+ax+b and x²+bx+a both no real roots iff (a,b)=(1,1),(2,2),(3,3). Distinct actual real roots equivalent discriminants positive; 12 ordered positive integer pairs ≤8. |
| COMC2022C4ab | [official 2022, pp.14–15](https://cms.math.ca/wp-content/uploads/2023/01/COMC2022-official-solutions-en.pdf#page=14) | Parts a,b only, exact sorted positive integer dimension triples. Volume36: counts of sticks/flats/boxes 1/4/3, volume210: flats/boxes 7/6. Formal universal bounded pair encoding with unique third coordinate then small kernel enumeration. |
| COMC2023B1 | [official 2023, p.5](https://cms.math.ca/wp-content/uploads/2024/01/comc2023-official-solutions-en.pdf#page=5) | Four uniform moves in cardinal directions, no consecutive identical; exact finite legal paths 108 and terminal (2,2) paths 2, ratio 1/54. Uniformity follows from one of four first moves and one of three legal subsequent moves; no general probabilistic theorem claimed. |
| COMC2023B2 | [official 2023, p.6](https://cms.math.ca/wp-content/uploads/2024/01/comc2023-official-solutions-en.pdf#page=6) | 26 exercise days at least20 minutes, 24 at least40, four exactly120, none over120; minimum total1320 minutes=22 h. Pointwise lower bound via two threshold indicators, sum and witness. Real-valued exercise duration covered, with integer witness. |

## Independent bounded public-prior screen

Fixed canonical Lean Workbook and Plus JSON: 140214 entries, SHA256 577430f83caf094f1d9b99c9a3d18d92130fa21e74939d1b528b39c1927a7b0c. Exact-number/source-ID/structural formula and natural-language fingerprints in `scan.py`, output `novelty_scan_raw.txt`. Also scan pinned miniF2F, ProofNet, Compfiles, Mathlib and all 922 baseline source modules at Batch17; see raw file. Searches on 2026-12-26 used the following queries and combinations (results chiefly source PDFs or plain non-Lean solution texts, not matching Lean declarations):

- COMC 2017 P(2017) Lean theorem github Pith; digit sum number of digits 999999;
- good division sum product COMC 2019 Lean github;
- COMC 2021 coefficient 1011 Lean GitHub theorem; COMC 2021 7 subgrid Lean theorem GitHub;
- COMC 210012 Lean theorem github ATLAS Trough Pith; 1011 even integer Lean mathematics COMC GitHub;
- COMC 2022 quadratic Lean theorem GitHub; integer container 210 Lean theorem GitHub COMC;
- COMC 2023 bug 54 Lean GitHub theorem; COMC 2023 exercising 22 Lean GitHub theorem;
- explicit named source-ID combinations COMC2022B4/C1/C4, COMC2023B1/B2, COMC2021B2/C2 and Lean ATLAS Trough CSLibFrontier Pith.

**Excluded:** COMC2019C3 good partition equals product was independently identified as exact source Crux MA117 / Workbook Plus6140 (combined row63461), already excluded in Batch16; whole module removed despite successful compile. Replaced by COMC2022B1, full canonical targeted natural/formal scan plus named web and local Mathlib/public corpora no exact prior Lean. Additional web queries "floor" "102" "-102" "614" Lean COMC github, COMC2022B1 Lean ATLAS Trough CSLibFrontier Pith, and "largest integer solution" "102" "smallest integer solution" Lean found ordinary problem and natural-language HuggingFace training examples, not a Lean declaration. See replacement_scan.py and replacement_scan_raw.txt.

**Earlier excluded:** COMC2023 C1 recursive evaluation F84=997 was found in canonical Workbook 43975, Plus67462 (row124783), including malformed formal statements, with a nearby altered-argument source Plus78822 (row136143). These count as existing attempted source formalizations and disqualify the candidate. The unrelated MiniF2F AIME1984P7 is a numeric fingerprint collision. Replaced by COMC2017C1, not located in the prior corpora.

The searches found no exact prior Lean statement or directly subsuming source-specific formalization among the ten selected targets. This does not establish world-first novelty. General Nat/Polynomials/Finset/real-analysis infrastructure is used by proofs and is not claimed new. Source PDFs’ local hashes recorded separately. Code and logs are locked independently.

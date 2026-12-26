# Batch 02: Number theory and algebra (10 independently implemented Lean proofs)

Screening date: 2026-12-26. The source documents are public organizer or publisher problem sheets. Every classification is encoded as an iff, including the converse. No claim of global originality: bounded searching did not locate an exact pre-existing Lean formalization; search indexing and corpus coverage are incomplete. Proofs were implemented independently of any Lean proof, using existing mathlib lemmas and kernel-checked tactics.

| File (theorem) | Primary problem source | Complete result and proof strategy |
|---|---|---|
| SwissMO2024N1 (`swissMO2024_n1`) | [Swiss MO 2024 second round N1](https://imosuisse.github.io/files/exams/second-round-2024-english.pdf) | Positive integers a,b,n, a,b divide n and (a+1)(b+1)=n iff (a,b,n)=(1,1,4),(1,2,6),(2,1,6),(2,3,12),(3,2,12). Reduce to a divides b+1 and b divides a+1; bound difference, classify small cases. |
| SwissMO2024N2 (`swissMO2024_n2`) | [Swiss MO 2024 second round N2](https://imosuisse.github.io/files/exams/second-round-2024-english.pdf) | Positive n has property that every signed divisor x has some signed divisor y with x+y dividing n iff n even. Use congruences modulo 2; choose y=x when the quotient n/x is even, and y=-x/2 when x is even. |
| SwissMO2025N2 (`swissMO2025_n2`) | [Swiss MO 2025 second round N2](https://imosuisse.github.io/files/exams/second-round-2025-english.pdf) | For positive a,b and prime p, p(a+b)=a²(2p²−pb+1) iff a=b=2p. Integer coercion handles subtraction without truncation; use prime divisibility, then substitute and bound. |
| SwissMO2026N1 (`swissMO2026_n1`) | [Swiss MO 2026 second round N1](https://imosuisse.github.io/files/exams/second-round-2026-english.pdf) | Prime p,q and positive n satisfying 20p+26q=n²+48 are exactly (3,2,8),(7,2,12). Modulo 4 forces q=2 and n=2k; factor (k−1)(k+1)=5p; prime factor case split. |
| SwissMO2026N2 (`swissMO2026_n2`) | [Swiss MO 2026 second round N2](https://imosuisse.github.io/files/exams/second-round-2026-english.pdf) | Positive n with n³ dividing product(n+1,…,n+6) iff n∈{1,2,3,6,12}. Polynomial expansion forces n dividing 720; finite certificate on Fin 721 uses ordinary kernel decide, not native_decide. |
| SwissMO2027N0 (`swissMO2027_n0`) | [Swiss MO 2027 junior second round N1 (archive N0), held December 2026](https://imosuisse.github.io/files/exams/second-round-junior-2027-english.pdf) | For positive m,n with mn=2026m+gcd(m,n), n=2027 and m∈{1,2027}. Bounds on gcd force n=2027; primality gives divisors. |
| SwissMO2027N1 (`swissMO2027_n1`) | [Swiss MO 2027 second round N1, held December 2026](https://imosuisse.github.io/files/exams/second-round-2027-english.pdf) | n>1 admits prime divisors p,q with n=p²+q²−1 iff n=12. Order p≤q; q divides (p−1)(p+1) forces q=p+1. Consecutive primes are 2 and 3. |
| MR2026J729 (`mr2026_j729`) | [Mathematical Reflections 2026 Issue 2 J729](https://www.awesomemath.org/wp-pdf-files/math-reflections/mr-2026-02/mr_2_2026_problems.pdf) | Integer (x,y) satisfying x⁴+y⁴−7xy/2=2026 are exactly (−6,5),(−5,6),(5,−6),(6,−5); use doubled integer equation, square inequalities to bound each variable by 6, then ordinary kernel decide over Fin 13 × Fin 13. |
| MR2026S721 (`mr2026_s721`) | [Mathematical Reflections 2026 Issue 1 S721](https://www.awesomemath.org/wp-pdf-files/math-reflections/mr-2026-01/mr_1_2026_problems.pdf) | Integers m,n with m−1,n−2,n−2m,2n−3m−1 all perfect squares iff (m,n)=(1,2). Express squares with natural roots; mod 4 forces their evenness; strong induction descends by division by 2. |
| MR2026J733 (`mr2026_j733`) | [Mathematical Reflections 2026 Issue 3 J733](https://www.awesomemath.org/wp-pdf-files/math-reflections/mr-2026-03/mr_3_2026_problems.pdf) | Real solution to x(x²+1)+y=5, y³+3xy(x+y)+z=60, z³+3z(x+y+z)(x+y)=−63 iff (1,3,−3). Add equations to obtain t³+t=2 for t=x+y+z; factor and positivity give t=1; telescoping cubes then yield x+y=4 and x=1 by odd-power injectivity. |

## Bounded exact-formalization screen

Web queries (each completed with no exact Lean theorem or proof located):
- SwissMO2024N1: `"Swiss Mathematical Olympiad" "2024" "(a+1)(b+1)" Lean GitHub Lean Workbook ProofNet`
- SwissMO2024N2: `"Swiss Mathematical Olympiad" "2024" "divisors may be negative" Lean GitHub miniF2F Lean Workbook`
- SwissMO2025N2: `"Swiss Mathematical Olympiad" "2025" "2p^2" "pb" Lean GitHub miniF2F`
- SwissMO2026N1: `"Swiss Mathematical Olympiad" "2026" "20p" "26q" Lean GitHub miniF2F ProofNet`; `site:github.com Lean "20 * p" "26 * q" "48" SwissMO`
- SwissMO2026N2: `"Swiss Mathematical Olympiad" "2026" "n+6" "n^3" Lean GitHub Lean Workbook`; `site:github.com Lean "n ^ 3" "n + 6" "Swiss" olympiad`
- SwissMO2027N0: `"Swiss Mathematical Olympiad" "2027" "2026m" "gcd" Lean GitHub miniF2F ProofNet`; `site:github.com ("SwissMO2027" OR "swiss_mo_2027" OR "Swiss Mathematical Olympiad") Lean "2026" "gcd"`
- SwissMO2027N1: `"Swiss Mathematical Olympiad" "2027" "prime divisors" "p^2" Lean GitHub Lean Workbook`; `site:github.com ("SwissMO2027" OR "swiss_mo_2027") "prime" "2027" Lean`
- MR2026J729: `"Mathematical Reflections" "J729" "2026" Lean GitHub ProofNet lean workbook`; `site:github.com lean ("J729" OR "S721") "Mathematical Reflections"`
- MR2026S721: `"Mathematical Reflections" "S721" "2026" Lean GitHub miniF2F ProofNet Lean Workbook`; same GitHub query
- MR2026J733: `"Mathematical Reflections" "J733" "2026" Lean GitHub miniF2F ProofNet Lean Workbook`; `site:github.com Lean "J733" "Ventullo" "60" "63"`; `site:huggingface.co/datasets Lean "3xy(x+y)" "60" "63"`

Local scan of mathlib 4.19.0 (Mathlib, Archive, Counterexamples), miniF2F Lean4, ProofNet and full canonical Lean Workbook + Plus JSON. Raw candidate record counts and previews are saved in novelty_scan_raw.txt; the scan script documents normalized mathematical fingerprint regexes. Relevant public projects: https://github.com/leanprover-community/mathlib4 , https://github.com/google-deepmind/miniF2F (public benchmark checkout), https://github.com/zhangir-azerbayev/ProofNet , https://huggingface.co/datasets/InternLM/Lean-Workbook . A regex scan cannot establish novelty under renaming, equivalent rewrites or private/unindexed files. Verify exact corpus origins using the recorded commits and download metadata in geometry-novelty.md.

## Verification

See VERIFICATION.txt. Strict warning-as-error compilation and axiom audit of each complete theorem, with no custom axioms, sorry or native_decide. Ordinary decide is used only for finite certificates and closed arithmetic.

Corpus results: miniF2F 507 records (commit f0a20e14c1eeccd859d51bb4c2b3ee487889c303), ProofNet 2799 records (commit 509ad79710ed4f46ff5c282ed5640c1aa9ac3f30), mathlib 158102 records: zero candidates for all ten after mathematical fingerprint refinement. Lean Workbook + Plus 140214 records: SwissMO2026N2 returned one unrelated mod-10 recurrence (76623); SwissMO2024N1 returned two unrelated divisibility implications (55012, 61686); MR2026S721 returned one unrelated factorial summation (73032); all other seven zero. These candidates were inspected and rejected as different statements.

To rerun the local fingerprint scan, supply the corresponding checkouts and downloaded JSON to:
```shell
python novelty_scan.py --mathlib-dir /path/to/mathlib4 --benchmark-dir /path/to/benchmarks --workbook-json /path/to/lean_workbook.json
```
The benchmark folder must contain `miniF2F/` and `ProofNet/`. A separate manual review of all candidate matches is necessary.

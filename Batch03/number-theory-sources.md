# Batch 03: Ten number-theory and algebra proofs

Checked 2026-12-26, using official public problem sheets. All ten files formalize the complete question (classification iff including realizability, or all constraints and conclusion). No claim of global first formalization.

| File | Primary source | Statement/result and proof |
|---|---|---|
| SwissMO2021N2 | [Swiss 2021 second round N2](https://imosuisse.github.io/files/exams/second-round-2021-english.pdf) | For n ≥ 2, the condition d²+n divides n²+d for every divisor d>1 of n holds iff n is prime. Composite n=dk implies d+k divides 2 using both d and k. |
| SwissMO2022N1 | [Swiss 2022 second round N1](https://imosuisse.github.io/files/exams/second-round-2022-english.pdf) | Positive m and prime p satisfy p²+pm=m³ iff both equal 2. Prime divisibility gives m=kp, followed by k³p=1+k. |
| SwissMO2022N2 | [Swiss 2022 second round N2](https://imosuisse.github.io/files/exams/second-round-2022-english.pdf) | For positive d dividing positive n, if n+1 divides d²+d+1, the quotient is exactly 1. With n=dk and quotient t, t≤d and t≡1 mod d. |
| SwissMO2023N1 | [Swiss 2023 second round N1](https://imosuisse.github.io/files/exams/second-round-2023-english.pdf) | Possible integer values of (pq+p^p+q^q)/(p+q), for primes p,q, are exactly {3}; numerator positivity permits natural-valued formulation without excluding a possible integer. Parity forces one prime 2, then coprimality excludes other odd prime. |
| MR2026J721 | [MR 2026 Issue 1 J721](https://www.awesomemath.org/wp-pdf-files/math-reflections/mr-2026-01/mr_1_2026_problems.pdf) | Real a,b,c, ab+bc+ca=3 and (a³+b³+c³)/3=(a−1)(b−1)(c−1)+1. Possible sums t are exactly 3 and −(3+√21)/2. Factor cubic under t²≥9; construct witnesses for both values. |
| MR2026J722 | [MR 2026 Issue 1 J722](https://www.awesomemath.org/wp-pdf-files/math-reflections/mr-2026-01/mr_1_2026_problems.pdf) | Positive a,b,c with 11a+5b+c≤24 imply 3/(ab)+1/(bc)+1/(ca)≥2. Tangent inequality 1/(uv)≥3−u−v via square factorization and positive denominators. |
| MR2026J724 | [MR 2026 Issue 1 J724](https://www.awesomemath.org/wp-pdf-files/math-reflections/mr-2026-01/mr_1_2026_problems.pdf) | Positive a,b,c imply (a³+bc)(b³+ca)(c³+ab)≥(abc)²(a+1)(b+1)(c+1). Expand using quartic sum-of-squares inequality twice. |
| MR2026J727 | [MR 2026 Issue 2 J727](https://www.awesomemath.org/wp-pdf-files/math-reflections/mr-2026-02/mr_2_2026_problems.pdf) | (y+2x)³+(x+2y)³−9(x³+y³)=9(x²+xy+y)=18 for reals iff y=1 and x=(−1±√5)/2. Reduce to xy(x+y)=1 and y(2−y)=1; verify both roots. |
| MR2026J730 | [MR 2026 Issue 2 J730](https://www.awesomemath.org/wp-pdf-files/math-reflections/mr-2026-02/mr_2_2026_problems.pdf) | Nonnegative x,y,z, 4x+3y+z=1: minimum of x+√(x²+y²+z²) is 4/13 at (3/52,3/13,1/13), maximum 1 at (0,0,1). Prove bounds by squared Cauchy and triangle inequality, verify attaining triples. |
| MR2026J735 | [MR 2026 Issue 3 J735](https://www.awesomemath.org/wp-pdf-files/math-reflections/mr-2026-03/mr_3_2026_problems.pdf) | a≥b≥1≥c>0, a+b+c=3 imply 1/a+1/b+1/c≥a²+b²+c². Expand reciprocal around 1; use nonnegative deviations a−1,b−1, and c≤1. |

## Bounded novelty screen

- Existing [lean-math-proofs project](https://github.com/HappySmallHongHong/lean-math-proofs) checkout: prior problem/module names checked and 239 theorem/lemma statement windows scanned, no exact match.
- Mathlib v4.19.0 158102 statement records, miniF2F 507, ProofNet 2799, compfiles 6021: no relevant candidates after fingerprints.
- Lean Workbook + Plus canonical JSON, 140214 records: 5 candidates for J724 with different constraints or right-hand side; 30 candidates for J735 with different coefficients or hypotheses. Full previews in novelty_scan_raw.txt. In particular Workbook Plus 33169 has the same inequality after cancelling 3, but a different and false unrestricted nonnegative hypothesis (a=1.9, b=c=0.55 is a counterexample); it is not the source's ordered hypothesis. No exact ordered statement located. All other eight final problems had zero candidates after refinement.
- **Excluded:** MR2026S731, identical Lean statements in Lean Workbook 13609 and Plus 58579, despite no completed proofs in those entries. Not counted or included.
- Web screen: queries on 2026-12-26 used the exact competition names, years, problem numbers/formulas plus Lean GitHub and selected benchmark names. Conventional mathematical solutions and unrelated hits are not evidence of a formalization.
  - `"Swiss Mathematical Olympiad" "2021" "d^2+n" Lean GitHub ProofNet miniF2F`
  - `"Swiss Mathematical Olympiad" "2022" "p^2" "m^3" Lean GitHub ProofNet`
  - `"Swiss Mathematical Olympiad" "2022" "d^2+d+1" Lean GitHub`
  - `"Swiss Mathematical Olympiad" "2023" "pq" "p^p" "q^q" Lean GitHub`
  - `site:github.com Lean "p ^ p" "q ^ q" "p + q" Swiss olympiad`
  - `site:github.com (lean OR lean4) ("SwissMO2021" OR "SwissMO2022" OR "swiss_mo_2021" OR "swiss_mo_2022") ("prime" OR "divisor")`
  - Each MR number J721/J722/J724/J727/J730/J735: `"Mathematical Reflections" "<number>" "2026" Lean GitHub`; combined targeted site:github.com queries as well.
  - No precise existing Lean statements/proofs found for the ten accepted files.
- Search methods are deliberately bounded by corpus coverage, indexing, variable names and expression fingerprints. They cannot guarantee worldwide novelty.

## Reproduction

Run each file individually with Lean 4.19.0 and mathlib v4.19.0: `lake env lean -DwarningAsError=true PATH_TO_FILE`; verify exit 0 and `#print axioms` reports standard dependencies only. See VERIFICATION.txt. Scan reproduction: `python novelty_scan.py --mathlib-dir /path/to/mathlib4 --benchmark-dir /path/to/benchmarks --workbook-json /path/to/lean_workbook.json --existing-repo /path/to/prior/repository`.

Primary-source equation check: direct PDF layout extraction confirmed p^p+q^q for SwissMO2023N1. The current theorem encodes the self-exponents, not crossed exponents.

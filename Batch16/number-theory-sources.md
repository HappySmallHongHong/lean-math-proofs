# Batch16 contest number/algebra — Canadian Open Mathematics Challenge

Primary official CMS solution PDFs downloaded previously; question boxes reproduce original statements. Physical PDF pages below. Mathematical descriptions here paraphrased; all proofs independently developed. Screen date 2026-12-26 (Shanghai).

| Module | Source | Complete mathematical target and proof method | Public exact-search fingerprint |
|---|---|---|---|
| COMC2014B2 | [B2 p3](https://cms.math.ca/wp-content/uploads/2024/06/comc2014-official-solutions-en.pdf#page=3) | Integer n²+6n+24 square iff n∈{4,−2,−4,−10}; factor difference of squares, all values and witnesses. | n^2+6n+24 perfect square Lean |
| COMC2014B4 | [B4 pp4–5](https://cms.math.ca/wp-content/uploads/2024/06/comc2014-official-solutions-en.pdf#page=4) | Rational telescoping sum f(x)=1/(x³+3x²+2x), closed form and sum>503/2014 iff n≥44. | 503 2014 reciprocal cubic telescoping Lean |
| COMC2014C4ab | [C4 a,b p9](https://cms.math.ca/wp-content/uploads/2024/06/comc2014-official-solutions-en.pdf#page=9) | Sum-of-squares characterization of quadratic x²+4x+a and quartic x⁴+2x³+(a−7)x²+(4−2a)x+a iff a≥4; actual real polynomial witnesses. Only subparts a,b, not (c). | a−7 4−2a sum of squares polynomial Lean |
| COMC2015C3 | [C3 abc p7](https://cms.math.ca/wp-content/uploads/2024/06/comc2015-official-solutions-en.pdf#page=7) | Both divisibility conditions; n3 iff m∈{−5,9}, all n existence, finiteness via divisor magnitude bound. | m−n+1 m+n+1 m²+n²+1 Lean |
| COMC2016B1 | [B1 p4](https://cms.math.ca/wp-content/uploads/2024/06/comc2016-official-solutions-en.pdf#page=4) | Monic cubic x³−10x²+Px−30 admitting three positive integer roots with multiplicity iff P=31; complete factorization, coefficient comparison and finitely many cases. | 10x² 30 positive integer roots Lean |
| COMC2016B4 | [B4 p6](https://cms.math.ca/wp-content/uploads/2024/06/comc2016-official-solutions-en.pdf#page=6) | Count positive n≤1000 whose positive successive floor divisions by 3 are never multiples of 3. Full quantified condition iff executable test of first seven quotients, exact finite set cardinality126 verified by kernel decide. | lucky 1000 divisible by3 COMC Lean |
| COMC2016C1 | [C1 abc pp7–8](https://cms.math.ca/wp-content/uploads/2024/06/comc2016-official-solutions-en.pdf#page=7) | AP midpoint and end repairs, d1=4,d2=8 for sample, general d2=2d1; all absolute magnitudes. Source part b calls d2 positive, but on an already-AP sequence it is zero; part c and official proof explicitly permit all triples. Formal magnitude uses intended nonnegative convention. | arithmetic sequence d1 d2 Lean |
| COMC2019C1 | [C1 abc p7](https://cms.math.ca/wp-content/uploads/2024/06/comc2019-official-solutions-en.pdf#page=7) | Decimal/ternary division-or-decrement recurrences; exact digit decomposition, f2019=12, maximum≤2019=28 attained1999, g≤100 max8 attained80. | f(2019) f(n/10) maximum Lean |
| COMC2020B1 | [B1 p4](https://cms.math.ca/wp-content/uploads/2024/06/comc2020-official-solutions-en.pdf#page=4) | Six strictly increasing positive integers, two-smallest average5 two-largest average22, max average31/2, attainment witness. | six distinct positive integers average22 5 Lean |
| COMC2021C3 | [C3 abcd physical p12–13](https://cms.math.ca/wp-content/uploads/2024/06/comc2021-official-solutions-en.pdf#page=12) | Exact six-digit game transitions rotation ±1001 with valid bounds; witnesses for 202122→313233 and 999999→0 in8; 11-divisibility and 1001-divisibility invariants, impossibility112233→0. | 112233 1001 999999 / 202122 313233 Lean |

## Bounded prior-art screening
Public queries combined exact fingerprints, Lean, GitHub, mathlib, CSLibFrontier, Pith, ATLAS, Trough. Results show official sources, ordinary mathematical expositions/reprints, no precise public Lean statement found. Full canonical 140214 Workbook/Plus and benchmark repos miniF2F, ProofNet, Compfiles, 862 prior project modules and pinned Mathlib scan in scan.py / novelty_scan_raw.txt. Canonical hits 10312 and 57835 solely unrelated factorization of 999999; Compfiles Imo2016P5 unrelated polynomial product with number503 and 2014, baseline BMO2015R1Q1 unrelated books/shelves "lucky" count. All remaining fixed-corpus scans no exact result. This bounded search does not establish global first formalization. Independent review tracked separately.

## Verification
Actual individually strict lake env lean -DwarningAsError=true ABS_FILE with Lean4.19.0 pinned mathlib c44e0c8ee63ca166450922a373c7409c5d26b00b in lean-math-proofs-batch16. See per-file logs, VERIFICATION.txt, and LOCKED_SHA256.txt. No sorry, admit, native_decide or custom axiom.


Final integration: COMC2016C1 adds an explicit zero-repair witness for (1,2,3); the original contest proof and other statements are unchanged. See [separate note](../Errata/COMC-2016-C1-RepairMagnitude.md). [Numerical screening counts](number-screen-counts.txt), [short screening script](number-screen.py).

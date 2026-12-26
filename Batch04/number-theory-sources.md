# Fourth batch: Number theory and algebra (10 competition proofs)

Date: 2026-12-26. All source links below are official organizer documents. Formulae checked against the actual problem sheets; the 2017 and 2019 Swiss papers were additionally inspected as rendered PDF images.

| File | Official source | Complete statement/result and method |
|---|---|---|
| SwissMO2017Z1 | [Swiss Preliminary 2017 Z1](https://imosuisse.github.io/files/exams/second-round-2017-english.pdf) | Positive m,n with lcm(m,n)−gcd(m,n)=mn/5 iff (4,20),(20,4). Clearing the denominator, let g=gcd and l=lcm; use gl=mn to derive (5−g)l=5g and classify g≤4. |
| SwissMO2017Z2 | [Swiss Preliminary 2017 Z2](https://imosuisse.github.io/files/exams/second-round-2017-english.pdf) | All integer values of (3a²+b)/(3ab+a), a,b>0, consist of 1 alone. Equation with natural quotient r is equivalent since numerator and denominator are positive. Show a divides b, write b=ak, bound r≤1 and exhibit a=b=1. |
| SwissMO2019N1 | [Swiss Preliminary 2019 N1](https://imosuisse.github.io/files/exams/second-round-2019-english.pdf) | Positive (a,b) satisfying ab+2=a³+2b iff (1,1),(3,25),(4,31),(5,41),(8,85). For a>2, use a−2 divides 6; classify bounded a and verify converse. |
| SwissMO2019N2 | [Swiss Preliminary 2019 N2](https://imosuisse.github.io/files/exams/second-round-2019-english.pdf) | n≥2 equals k²+d² for k its least divisor >1 and d a positive divisor iff n=8 or 20. Nat.minFac n models k; write d=kt and use t divides k; parity forces k=2. |
| SwissMO2025FinalQ2 | [Swiss Final 2025 Q2](https://imosuisse.github.io/files/exams/final-round-2025-english.pdf#page=1) | Positive-domain/positive-valued f such that y min(f(xy),f(x))=min(f(x/y),f(x)) for x,y>0 iff f(x)=c/x (c>0) throughout positive domain. Derive strict decrease for y>1 and homogeneous scaling; converse by min case split. Total real function's behavior outside positive domain is irrelevant. |
| SwissMO2024FinalQ6 | [Swiss Final 2024 Q6](https://imosuisse.github.io/files/exams/final-round-2024-english.pdf#page=2) | Real f with f(x+y)f(x−y)≥f(x)²−f(y)² everywhere, strict somewhere, is nonnegative everywhere or nonpositive everywhere. Add swapped inequalities, infer oddness from sign change, then derive contradiction with strictness. |
| Austrian2024PreliminaryP1 | [Austrian 2024 Preliminary P1](https://oemo.at/OeMO/solutions/ZWF/2024#page=1) | For β≠0, f(αf(x)+f(y))=βx+f(y) for every real x,y iff α=β and f(x)=x+c with (1+α)c=0. Injectivity and x=0 substitution reduce to affine solutions; test both coefficients. |
| Austrian2026RegionalP4 | [Austrian 2026 Regional P4](https://www.oemo.at/OeMO/Downloads/datei/1456/download#page=1), [official solutions](https://www.oemo.at/OeMO/Downloads/datei/1457/download#page=3) | Infinitely many natural square numbers 3^k+3^n with k,n>0; no square 7^k+7^n. First proof constructs distinct (2·3^j)² for j≥1; second observes residue 2 mod 3. Both assertions proved. |
| Austrian2026FinalP4 | [Austrian 2026 Final P4](https://oemo.at/OeMO/problems/BWF/2026#page=2), [official solutions](https://oemo.at/OeMO/solutions/BWF/2026#page=3) | Exactly α∈{0,2} admit real function f with f(f(x)+y)=αx+f(x+f(f(y))) for all reals. Nonzero parameter forces surjectivity then injectivity; f(0)=0 and f(x)=(1−α)x; substitution yields α(α−2)=0. Explicit witness for each. |
| Austrian2026PreliminaryP1 | [Austrian 2026 Preliminary P1](https://oemo.at/OeMO/solutions/ZWF/2026#page=1) | For n≥2, nested radical √(2+∛(3+…+n-th-root(n)))<2. Recursive nest k m has m+1 roots (starting degree k), and nest 2 (n−2) is exactly the expression. Inside-out induction bounds every root by 2 using k+2≤2^k. |

## Bounded novelty screen
- Current project (141 modules; 360 declaration windows), Mathlib v4.19.0 (158102 windows), miniF2F (507), ProofNet (2799), compfiles (6021), full Lean Workbook + Plus (140214 records). Exact fingerprints in novelty_scan.py, results in novelty_scan_raw.txt.
- Excluded SwissMO2018N2 because identical natural-language question already has a Lean Workbook Plus declaration 13163 (its formal hypothesis is incomplete, but that is still sufficient for exclusion). Replaced it with Austrian2024PreliminaryP1. Swiss2024 Final Q6 had three related but nonmatching Workbook entries: equalities with other domains or continuity hypotheses, rather than an everywhere inequality and a strict instance.
- Web and bounded ATLAS/Trough search, all on 2026-12-26: competition names/years/problem formulas plus Lean GitHub for all ten candidates. Specific queries:
  - `"Swiss mathematical Olympiad" "2019" "ab+2" "a^3" Lean GitHub`
  - `"Swiss mathematical Olympiad" "2019" "smallest divisor" "d^2" Lean GitHub`
  - `"Swiss mathematical olympiad" "2017" "lcm" "gcd" "mn" Lean GitHub`
  - `"Swiss mathematical olympiad" "2017" "3a" "3ab" Lean GitHub`
  - `"Swiss mathematical olympiad" "2025" "min" "f(xy)" Lean GitHub`
  - `"Swiss mathematical olympiad" "2024" "f(x+y)" "strict" Lean GitHub`
  - `"Austrian Mathematical Olympiad" "2024" "f(αf(x)" "β" Lean GitHub`
  - `"Austrian Mathematical Olympiad" "2026" "7" "square numbers" "Janous" Lean`
  - `"Austrian Mathematical Olympiad" "2026" "f(f(x)" "alpha" Lean`
  - `"Austrian Mathematical Olympiad" "2026" "Janous" "nested" "root" Lean`
  - `site:trough.jackmccarthy.org/roadmap/atlas ("Swiss Mathematical Olympiad" OR "Austrian Mathematical Olympiad")`; same query restricted to `site:github.com/facebookresearch/atlas-lean`
  - Trough exact formula variants `"smallest divisor" "square" "8" "20"`, `"lcm" "gcd" "mn" "5"`, `"f(f(x)+y)" "f(x+f(f(y)))"`, `"f(x+y)" "f(x-y)" "f(x)^2" "f(y)^2"`, and `"f(αf(x)+f(y))" "βx"` under `site:trough.jackmccarthy.org/roadmap/atlas`. Reviewed related ATLAS search hits (e.g. dense-set lcm and congruence definitions, not these contest problems).
  - `site:github.com Lean "a * f x + f y" "b * x + f y"` and `site:github.com/facebookresearch/atlas-lean "Austrian" "Janous" "2024"` for replacement.
- No exact existing Lean declaration was located for the ten accepted problems. This is bounded evidence, not a proof of worldwide novelty or a complete ATLAS local clone search.

## Verification
Lean 4.19.0/mathlib v4.19.0, individual `lake env lean -DwarningAsError=true` runs plus printed axiom lists; see VERIFICATION.txt and logs. All proofs have no sorry, native_decide, or custom global axioms.

# Batch05 — contest number theory and algebra (10 accepted)

Screening date: 2026-12-26. Earlier repository snapshot: `lean-math-proofs-batch05`, commit 2169fc5 (202 prior modules). Each item below is a complete equivalent formalization of the named official mathematical problem. No claim of global first formalization is made. Search is bounded by indexed public web and the recorded corpora; a prior exact declaration containing a placeholder, if located, is sufficient to exclude.

| Module | Official problem source | Faithful mathematical content and proof strategy |
|---|---|---|
| BMO2022R1Q1 | [BMO Round 1, 2022/23, 16 Nov 2022, Q1](https://bmos.ukmt.org.uk/home/bmo1-2023.pdf#page=2) | Classify 3-digit n for which the number of digit-2 occurrences in house numbers 1 through n is a positive divisor of n. Explicit digit-count formula and finite checked classification over 900 n; kernel `decide`, not native execution. |
| BMO2023R1Q2 | [BMO Round 1, 2023/24, 15 Nov 2023, Q2](https://bmos.ukmt.org.uk/home/bmo1-2024.pdf#page=2) | Either recurrence choice yields all consecutive differences divisible by the initial difference. The pair indexed 2023,2024 consecutive implies initial pair consecutive. |
| BMO2023R1Q4 | [BMO Round 1, 2023/24, Q4](https://bmos.ukmt.org.uk/home/bmo1-2024.pdf#page=2) | Positive n with n·2^n+1 square iff n=2 or 3. Factor the square minus one, use parity and coprimality of adjacent integers, exclude n≥5 by a power-of-two bound; check remaining cases. |
| BMO2024R1Q5 | [BMO Round 1, 2024/25, 20 Nov 2024, Q5](https://bmos.ukmt.org.uk/home/bmo1-2025.pdf#page=2) | Prime p and least n>1 with p dividing n^6−1 imply divisibility for n+1 or n+2. Work in ZMod p, factor x^6−1, use minimality and handle small p. |
| BMO2025R1Q2 | [BMO Round 1, 2025/26, 19 Nov 2025, Q2](https://bmos.ukmt.org.uk/home/bmo1-2026.pdf#page=2) | Solve x²+2yz=4, y²+2zx=4, z²+2xy=1 over reals, exactly (2,0,1),(0,2,1),(−2,0,−1),(0,−2,−1). Factor the first difference; use sum and square identities. |
| BMO2025R2Q1 | [BMO Round 2, 2024/25, 22 Jan 2025, Q1](https://bmos.ukmt.org.uk/home/bmo2-2025.pdf#page=2) | Every reciprocal 1/n (positive integer n) is sum of finitely many distinct reciprocal triangular numbers. Choose indices n through 2n−1 and telescope; prove triangular indices injective and positivity. |
| Austrian2021FinalP1 | [ÖMO Bundeswettbewerb final 2021, P1](https://oemo.at/OeMO/solutions/BWF/2021#page=1) | For pairwise distinct natural numbers including 0, (a³+b³+c³)/3≥abc+a+b+c, equality iff consecutive integers in any ordering. Express via the sum of pairwise squared differences, sort variables, use integer gaps≥1. Nonnegative integer variables are equivalent to the source natural domain. |
| Austrian2021PreliminaryP1 | [ÖMO Zwischenwettbewerb 2021, P1](https://oemo.at/OeMO/solutions/ZWF/2021#page=1) | Positive a,b,c summing to 1: a/(2a+1)+b/(3b+1)+c/(6c+1)≤1/2, equality iff (a,b,c)=(1/2,1/3,1/6). Individual quadratic bounds with equality conditions. |
| Austrian2022FinalP1 | [ÖMO Bundeswettbewerb final 2022, P1](https://oemo.at/OeMO/solutions/BWF/2022#page=1) | Determine positive-integer functions with a−f(b) dividing af(a)−bf(b). Exactly the identity on positive integers. Plug a=f(b) for involution, derive f(1)=1 and mutual divisibility. Signed divisor formulation uses ℤ, restricted to positive inputs and outputs. |
| Euclid2025Q9c | [CEMC 2025 Euclid Q9(c)](https://cemc.uwaterloo.ca/sites/default/files/documents/2025/2025EuclidContest.html) ([solution](https://cemc.uwaterloo.ca/sites/default/files/documents/2025/2025EuclidSolution.html)) | For n>3, exhibit two distinct four-term positive integer arithmetic progressions of step 2n whose cubic has three distinct rational roots. Classical witnesses for means 2n²+1 and n²+2; algebraic root verification. Separate detailed record [detailed search record](euclid-q9c-source.md). |

**Clarification for BMO2022R1Q1:** the exact condition is `∃ k>0, countTwo n * k = n`; the count divides the number n.

## Public-search queries
Each search combines the exact competition/years/formulas and Lean/GitHub. No identical public Lean statement or proof was located in returned results. Ordinary mathematical solutions and related general algebra were inspected but not counted as Lean duplicates.

- "British Mathematical Olympiad" "2025" "x^2" "2yz" "Lean" GitHub
- "British Mathematical Olympiad" "2023" "2023" "2024" "consecutive integers" Lean GitHub
- "British Mathematical Olympiad" "2023" "n" "2^n" "square" Lean formalization GitHub
- "British Mathematical Olympiad" "2024" "(n+1)^6" "(n+2)^6" Lean GitHub
- "British Mathematical Olympiad" "2025" "reciprocals" "triangular numbers" Lean GitHub
- "British Mathematical Olympiad" "2022" "houses" "digit 2" Lean GitHub
- "Austrian Mathematical Olympiad" "2022" "a-f(b)" Lean GitHub
- "Austrian Mathematical Olympiad" "2021" "2a+1" "6c+1" Lean GitHub
- "Austrian Mathematical Olympiad" "2021" "a^3+b^3+c^3" "pairwise distinct" Lean GitHub
- site:github.com Lean "a ^ 3 + b ^ 3 + c ^ 3" "a * b * c + a + b + c"
- site:trough.jackmccarthy.org/roadmap/atlas "distinct" "a^3+b^3+c^3" "abc" "a+b+c"
- site:github.com/facebookresearch/atlas-lean "Austrian" "Czakler" "2021"
- site:trough.jackmccarthy.org/roadmap/atlas ("British Mathematical Olympiad" OR "Austrian Mathematical Olympiad")
- site:github.com/facebookresearch/atlas-lean ("British Mathematical Olympiad" OR "Austrian Mathematical Olympiad")
- Euclid2025Q9c individual exact queries recorded in separately supplied source manifest.

## Local corpus
See `novelty_scan.py` and `novelty_scan_raw.txt` for exact fingerprints, each corpus count, and candidate passages. miniF2F 507 (f0a20e14c1eeccd859d51bb4c2b3ee487889c303); ProofNet 2799 (509ad79710ed4f46ff5c282ed5640c1aa9ac3f30); Compfiles 6021 (3bea83daec5469bae39cb4db5e2b2143347548c2); Mathlib 158102 statement windows (c44e0c8ee63ca166450922a373c7409c5d26b00b); full canonical Lean Workbook & Plus 140214 natural and formal statements (revision 4db66c03298bb5a20b5b1e1923d8f42051a4851f). Search prior project declarations as well as public webpages.

Related but not matching: Workbook IDs 5252/30079 and Plus 23074 formalize a first-n triangular reciprocal sum expression rather than the BMO2025R2Q1 existence statement for each 1/n. Austrian2021FinalP1 has nine substring hits, each distinct in hypotheses or objective; reviewed against the exact integer inequality/equality. Euclid witness-expression coincidences are unrelated (see separate manifest).

Excluded preliminary candidates: Austrian2022PreliminaryP1 exact declaration already located in Workbook Plus 77883, with related IDs 17675,43941,48046. Austrian2023FinalP1 general alpha parameter is conservatively excluded because special case alpha=−1 already formalized (Workbook 4564,6574,30406,41369 etc). Neither source code is included in the ten accepted modules.

## Verification
Each accepted module is independently checked with `lake env lean -DwarningAsError=true <file>` under pinned Lean and Mathlib, and prints theorem axioms. See `VERIFICATION.txt` and individual `logs/`. No placeholders, native_decide or custom global axioms; standard axioms only.

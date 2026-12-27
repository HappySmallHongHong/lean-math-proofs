# Sources, statement correspondence and search notes

**Batch 19:** [60 source-specific records](Batch19/README.md), verified source correspondence, bounded screening, strict checks and light review.

**Batch 18:** [60 additional annotated source records](Batch18/README.md), bounded screening, individual strict checks, independent review and separately indexed corrections.

**Batch 17:** [60 additional source and proof records](Batch17/README.md). Independent review, actual strict verification, public prior-art screening, and separate local corrections.

**Batch 16:** [60 additional source and proof records](Batch16/README.md). Bounded public screening, source correspondence and actual strict verification; local corrections indexed separately in [Errata](Errata/README.md).

**Batch 15:** [60 additional source and proof records](Batch15/README.md). Bounded public screening, source correspondence and actual strict verification; local corrections indexed separately in [Errata](Errata/README.md).

**Batch 14:** [60 additional source and proof records](Batch14/README.md). Bounded public screening, source correspondence and actual strict verification; local corrections indexed separately in [Errata](Errata/README.md).

**Batch 13:** [60 additional source and proof records](Batch13/README.md). Bounded public screening, source correspondence and actual strict verification; independently checked local corrections indexed in [Errata](Errata/README.md).

**Batch 12:** [60 additional source and proof records](Batch12/README.md). Bounded public screening, source correspondence and actual strict verification; independently checked local corrections indexed in [Errata](Errata/README.md).

**Batch 11:** [60 additional source and proof records](Batch11/README.md). Bounded public screening, source correspondence and actual strict verification; independently checked local corrections indexed in [Errata](Errata/README.md).

**Batch 10:** [60 additional source and proof records](Batch10/README.md). Bounded public screening, source correspondence and actual strict verification; independently checked local corrections indexed in [Errata](Errata/README.md).

**Batch 09:** [60 additional source and proof records](Batch09/README.md). Public bounded screening, strict source checks and separate scoped corrections indexed in [Errata](Errata/README.md).

**Batch 08:** [60 additional source and proof records](Batch08/README.md). Independent checked corrections to source claims and precise boundaries are separately indexed in [Errata](Errata/README.md).

**Batch 07:** [60 additional source and proof records](Batch07/README.md). Includes source-specific mathematical correspondence and public prior-art exclusions; three separate checked corrections are indexed in [Errata](Errata/README.md).

**Batch 06:** [60 additional source and proof records](Batch06/README.md); [independently verified mathematical corrections](Errata/README.md) are separately indexed and not double counted.

**Batch 05:** [60 additional source and proof records](Batch05/README.md). Includes precise scope, public prior-art exclusions and lightweight independent review.

**Batch 04:** [60 additional source and proof records and one replacement](Batch04/README.md). [Later Batch 03 public prior-art correction](Batch04/PRIOR_ART_UPDATE.md).

**Batch 03:** [60 additional source and proof records](Batch03/README.md).

**Batch 02:** [60 new source and proof records](Batch02/README.md). The following material concerns the original Batch 01. **Correction from the stricter public corpus screen:** Austrian2023PreliminaryP1 has a prior unfinished exact public Lean statement in the Lean Workbook, so it does not count toward the screened novelty target. See [Batch 01 recheck](Batch02/Batch01NoveltyRecheck.md).



---

First batch: 20 distinct source problems. Checked 2026-12-26. Each file contains its own original mathematical formalization; the project is an AI-assisted student learning attempt. Existing proofs could exist outside the indexed sources. The [Compfiles catalog](https://dwrensha.github.io/compfiles/all.html) was also consulted; exact contest identifiers and characteristic statements were searched in public indexed resources.


---

# Number theory tranche

These four specific competition/journal problems were selected from primary published question papers. They are mathematical results with known informal solutions or reasonable elementary proofs; none is claimed to solve open research mathematics. Public web searches for each problem's name, distinctive formula/phrasing and Lean/GitHub keywords on 2026-12-26 located no matching complete public Lean proof. Search results do not exhaust private or unindexed repositories, newer versions of libraries, or alternate mathematical formulations. Mathlib v4.19.0 source (Mathlib, Archive, Counterexamples) was also searched using contest identifiers and distinctive names/phrases, with no matching named contest proof found. This is a bounded search, not a claim of first-ever formalization.

## 1. CJMO2025J1.lean — Canadian Junior Mathematical Olympiad 2025 J1

- **Primary source:** [Official problem paper, J1](https://cms.math.ca/wp-content/uploads/2025/03/CJMO2025-problems.pdf).
- **Formal theorem:** `Lean20.NumberTheory.CJMO2025J1.cjmo_2025_j1`. For integers (a,d), with (d≠0) and (a+md=1) at some nonnegative integer index (m), the set of integer values (x) that occur in the progression and are cubes is infinite.
- **Proof outline:** Map each nonnegative integer (t) to ((1+td)^3). It equals (1+dL) for (L=t((td)^2+3td+3)≥0), since the quadratic factor is positive for all integers, including negative (d). Thus it belongs at index (m+L). Injectivity follows from the nonzero difference (d) and injectivity of cubing on integers. The proof counts infinitely many distinct values, not just indices.
- **Novelty-screening queries:** `"CJMO" "2025" "perfect cubes" Lean theorem proof formalization`; `site:github.com "CJMO2025" "Lean"`. Results included official paper and conventional solutions, not a matching formal proof.

## 2. BMO2025Q1.lean — British Mathematical Olympiad Round 1, November 2025, Q1

- **Primary source:** [Official question paper, Q1](https://bmos.ukmt.org.uk/home/bmo1-2026.pdf).
- **Formal theorem:** `Lean20.NumberTheory.BMO2025Q1.bmo1_2025_q1`. For a prime (p) and positive exponent (n), there are three distinct positive terms (a,b,c) with (a∣ b∣ c) and sum (p^n) exactly when the power differs from 2, 3, 4, 5 and 8. For distinct positive integers, divisibility forces the strictly increasing order used in the Lean definition.
- **Proof outline:** A proper divisor is at most half the dividend, so the sum is at least seven; eight forces the incompatible triple (1,2,5). An odd integer (m≥7) has a ramp (1,2,m-3). A power of two with exponent at least four is obtained by scaling the ramp (1,3,12) for sixteen. These cover all remaining positive prime powers.
- **Novelty-screening queries:** `"BMO" "2025" "ramp" "Lean" formalization theorem prover`; `site:github.com "ramp" "BMO" lean theorem 2025`; `"prime" "ramp" "BMO1" 2025 mathematic olympiad Lean4 github`. Results included ordinary solutions/marker reports, not matching Lean code.

## 3. SwissMO2025N1.lean — Swiss Mathematical Olympiad Second Round 2025, N1

- **Primary source:** [Official English paper, N1](https://mathematical.olympiad.ch/fileadmin/user_upload/Archiv/Intranet/Olympiads/Mathematics/deploy/exams/2025/SecondRound/Exam/englishSecondRound2025.pdf); [official archive entry](https://imosuisse.github.io/exams/second-round-2025/).
- **Formal theorem:** `Lean20.NumberTheory.SwissMO2025N1.swiss_mo_2025_n1`. For positive (a,b), the ratio (gcd(a+b,ab)/gcd(a,b)) has an exact positive integer value, and every positive integer is attained by some positive (a,b). The Lean statement uses exact multiplication against the positive denominator, avoiding accidentally proving only a statement about truncating natural-number division.
- **Proof outline:** The common divisor of (a,b) divides (a+b) and (ab), hence their gcd; positivity yields a positive integer quotient. For (k≥2), choose (a=k) and (b=k(k-1)). The denominator is (k), the numerator (k^2); for (k=1) take (a=b=1).
- **Novelty-screening queries:** `"Second Round 2025" "N1" Swiss Mathematical Olympiad gcd Lean formalization`; `"Swiss Mathematical Olympiad" "quotient" "gcd" "Lean" GitHub 2025`; `"gcd(a+b,ab)" "Lean" theorem Swiss 2025`. Found original paper and other unrelated gcd formalizations, but no matching proof of this problem.

## 4. MR2026S728.lean — Mathematical Reflections 2026, issue 2, S728

- **Primary source:** [Published problem list, S728](https://www.awesomemath.org/wp-pdf-files/math-reflections/mr-2026-02/mr_2_2026_problems.pdf) (proposed by Alessandro Ventullo).
- **Formal theorem:** `Lean20.NumberTheory.MR2026S728.math_reflections_2026_s728`. Given natural-number primes (p,q,r), with (p≡ q≡1 mod  r) and (p^3-q^3>3pqr+r^3), prove (p^3-q^3≥2(3pqr+4r^3)). This is equivalent to the requested inequality with the left-hand side divided by 2. The source expresses an integer congruence; on these primes (r>1), it is exactly the residue-equals-one assumptions used in Lean.
- **Proof outline:** Let (d=p-q); the congruences imply (d=kr) for an integer (k). The hypothesis guarantees (d>0), and the algebraic identity (p^3-q^3=d^3+3pqd) excludes (k≤1). Therefore (d≥2r). Monotonicity of the cube on nonnegative values and the product term yields the stated bound. The integer operations in Lean (rather than truncated natural subtraction) and doubled conclusion preserve the original inequality.
- **Novelty-screening queries:** `"S728" "Ventullo" "Lean" p q r primes formalization mathematical reflections`; `site:github.com lean "Mathematical Reflections" "S728"`; `"p^3-q^3" "3pqr" "Lean" r prime theorem`. A different prime-cube expression appeared in a Lean dataset, but it did not have the hypotheses or conclusion of this problem; no matching complete proof was located.

## Verification record

Each of the four files was individually type-checked, debugged where necessary, then independently rerun with `lake env lean -DwarningAsError=true <file>` under Lean 4.19.0 and mathlib4 v4.19.0 (commit `c44e0c8ee63ca166450922a373c7409c5d26b00b`). All commands returned exit code 0 with no warnings. Each principal theorem reports only `[propext, Classical.choice, Quot.sound]` in `#print axioms`; no custom axioms, `sorryAx`, or native runtime trust appear. See the accompanying `NUMBER_THEORY_VERIFICATION.txt` for exact outputs and file hash values. The primary source/problem identifiers and the mathematically equivalent theorem statements were rechecked against the original publication.


---

# Inequalities — Austrian Mathematical Olympiad tranche

These four independent problems have conventional published mathematical solutions, so the contribution here is the machine-checked formalization, not a claim of new mathematical discoveries. All formal statements retain the original real domains, hypotheses and conclusions. They were selected from the national competition's official solution sheets, which credit the problem proposers. The wording below paraphrases the mathematical statements. The proof files implement original Lean code, with mathematical strategies informed by or adapted from the cited solutions.

Public novelty check (2026-12-26): queried web search with competition year, problem proposer, inequality, and Lean/formalization; GitHub-indexed searches `site:github.com "Austrian" "<year>" "<proposer>" "Lean" inequality` returned no results for each of these four. A text search for Austria/Austrian in [the Compfiles catalog](https://dwrensha.github.io/compfiles/all.html) also returned no matches. This is evidence that no matching publicly indexed formalization was located, not proof that none exists anywhere (including private repositories, alternative names or non-indexed code).

## Austrian2023PreliminaryP1.lean

- Competition: 54th Austrian Mathematical Olympiad, National Competition Preliminary Round, 29 April 2023, problem 1. Proposed by Josef Greilhuber.
- [Official source](https://oemo.at/OeMO/solutions/ZWF/2023#page=1).
- Statement: Given four real numbers strictly between zero and one summing to two, establish
  `sqrt ((1-a)*(1-b)*(1-c)*(1-d)) ≤ (a*c+b*d)/2`.
  Determine whether equality occurs infinitely often.
- Verified theorem targets: `Austrian2023PreliminaryP1.solution` proves the inequality and characterizes equality by `a^2+c^2=b^2+d^2`. `Austrian2023PreliminaryP1.infinite_equality_cases` proves the set of equality quadruples is infinite, via an explicitly injective family of quadruples.
- Proof idea: polynomial identity obtained by substituting the constraint, plus nonnegativity of a square. For the infinity part, use `(t,t,1-t,1-t)` with `t=1/(n+2)` for every natural number n.

## Austrian2024FinalP1.lean

- Competition: 55th Austrian Mathematical Olympiad, National Competition Final Round, day 1, 29 May 2024, problem 1. Proposed by Walther Janous.
- [Official source](https://oemo.at/OeMO/solutions/BWF/2024#page=1).
- Statement: Find the least real C for which
  `(x+y)^2*(x^2+y^2+C)+(1-x*y)^2 ≥ 0`
  for every real x and y, and identify the equality locations at that least C.
- Formal theorem targets: `Austrian2024FinalP1.admissible_iff` proves the set of all admissible C is exactly those ≥ −1, and `Austrian2024FinalP1.least_constant` proves this is a least element of the admissible set; `Austrian2024FinalP1.equality_iff` proves both equality points, x=y=±sqrt(1/3).
- Proof idea: write the polynomial as a sum of two squares plus `(C+1)*(x+y)^2`; evaluate at x=y=sqrt(1/3) for necessity.

## Austrian2025PreliminaryP1.lean

- Competition: 56th Austrian Mathematical Olympiad, National Competition Preliminary Round, 3 May 2025, problem 1. Proposed by Karl Czakler.
- [Official source](https://oemo.at/OeMO/solutions/ZWF/2025#page=1).
- Statement: For pairwise distinct nonnegative real a,b,c, establish the strict bound
  `4 < (a+b+c)*(a/(b-c)^2+b/(c-a)^2+c/(a-b)^2)`.
- Formal theorem target: `Austrian2025PreliminaryP1.solution`.
- Proof idea: explicitly cover the three minimum-element cases by cyclic permutations. Translate the minimum to zero, obtaining two positive distinct differences A,B. Their reduced inequality follows after multiplying through by positive A²B²: the excess factors as `(A-B)^2*(A^2+3*A*B+B^2)`.

## Austrian2026RegionalP1.lean

- Competition: 57th Austrian Mathematical Olympiad, Regional Competition, 26 March 2026, problem 1. Proposed by Karl Czakler.
- [Official source](https://www.oemo.at/OeMO/Downloads/datei/1457/download#page=1).
- Statement: For positive reals a,b with `(a+4)*(b+1)=24`, show `13 ≤ a^2+b^2` and that equality is equivalent to `a=2 ∧ b=3`.
- Formal theorem targets: `Austrian2026RegionalP1.solution`, with explicit attained equality `Austrian2026RegionalP1.sharp`.
- Proof idea: derive `(4*a+6*b-26)*(a+4)=4*(a-2)^2`. Since a+4 is positive, `4*a+6*b-26≥0`; the residual `a^2+b^2-13` is that expression plus the two squares `(a-2)^2+(b-3)^2`. Vanishing of both squares proves necessity, and the equality values give sufficiency.

## Verification

All four files passed the first compilation; a non-semantic style warning in the 2025 file was removed. All four files then passed a second independent compilation with `-DwarningAsError=true`, exit code 0, using Lean 4.19.0 / mathlib commit `c44e0c8ee63ca166450922a373c7409c5d26b00b`. The eight printed theorem axiom dependencies are exactly `[propext, Classical.choice, Quot.sound]`. No placeholder axioms, custom axioms, native computations, or admitted proofs. File hashes and detailed results are recorded in `INEQUALITIES_VERIFICATION.txt`.


---

# Additional verified inequality in the first batch

2024 Austrian Mathematical Olympiad, Junior Regional Competition P1 (Karl Czakler, 11 June 2024). [Official source](https://oemo.at/OeMO/Downloads/datei/1186/download#page=1).
If positive reals x,y satisfy x+y=1, show (x+1)/y+(y+1)/x ≥ 6 and characterize equality. Equality holds precisely at x=y=1/2.
Lean theorem `Austrian2024JuniorRegionalP1.solution` proves the original inequality and exact equality condition by the identity
`((x+1)/y+(y+1)/x-6)*(x*y)=2*(x-y)^2`
under the stated constraints. The problem was published with an informal solution; the original Lean formalization uses algebraic factorization.
Public novelty check: exact competition/year/proposer + Lean and Junior searched on GitHub/web returned no results. Compfiles catalog has no Austria match. This is not a claim of worldwide novelty.


---

# Sequence, recurrence and functional-iteration formalizations

## Provenance and novelty-screening protocol

Sources are the original contest issuers or educational publisher; problem descriptions below are mathematical paraphrases rather than copied textual statements. The proofs are independently written Lean 4 code (using standard mathlib results and tactics). On 2026-12-26 (Shanghai time), general web searches and four problem-specific site:github.com queries were run; they returned no pre-existing Lean solution matching these exact tasks. This is a preliminary screen of public indexed material, not a proof that no prior solution exists. The approaches may overlap with standard human mathematics. No claim of mathematical discovery or globally first formalization is made.

## 1. COMC 2000 A2 — Alternating sum

- Source: Canadian Mathematical Society, [2000 COMC contest, part A question 2](https://www2.cms.math.ca/Competitions/COMC/examarchive/comc2000-exam-en.pdf#page=2).
- Mathematical statement: Sum the sequence -9, 18, -27, 36, ... until its sum is 180. Find n.
- Full formal statement: `COMC2000A2.answer (n : ℕ) : partialSum n = 180 ↔ n = 40`.
- Encoding: zero-based term i equals ±9(i+1), negative for even i. Recursive sum is separately shown equal to the finite sum on the first n indices.
- Proof: adjacent terms pair to 9; induction proves S(2k)=9k and S(2k+1)=-9(k+1). Hence 40 is the unique solution.
- Search evidence: “Lean formal proof COMC 2000 alternating sum 180 GitHub” surfaced contest solutions, not Lean code; “site:github.com COMC2000 Lean alternating” returned no results.

## 2. COMC 2018 C1 — Pentagonal pyramid rearrangement

- Source: Canadian Mathematical Society, [2018 COMC Official Solutions, C1 (including question)](https://www2.cms.math.ca/Competitions/COMC/examarchive/comc2018-official-solutions-en.pdf#page=9).
- Mathematical statement: The n-th pentagonal layer uses P(n) cans, starting 1,5,12,22,..., with successive additions 3n+1 when moving from n to n+1. A triangular layer uses T(n)=1+⋯+n cans. For a 15-layer pentagonal pyramid, find its bottom-layer count and the size of each layer in the equal 15-layer prism. Prove every height n≥2 can be rearranged into a triangular prism of the same height without leftovers.
- Full formal statements: `COMC2018C1.part_a`, `part_b`, and `part_c`. These prove P(15)=330; equal layer size is uniquely 120; and there is a bijection between pentagonal slots indexed by dependent pairs and the triangular prism slots.
- Proof: inductively P(n+1)=T(n+1)+n(n+1), then inductively `pyramid n=n*tri n`. Fintype cardinality equivalence supplies the rearrangement, not only equality of totals.
- Search evidence: “Lean mathlib formal proof COMC 2018 pentagonal pyramid triangular prism GitHub” returned contest and discussion pages, not Lean proofs; “site:github.com COMC2018 lean pentagonal” returned no results.

## 3. NRICH — And so on, and on, and on

- Source: University of Cambridge, [NRICH And so on - And on - And On](https://nrich.maths.org/problems/and-so-and-and).
- Mathematical statement: define f₀(x)=1/(1−x), fₙ₊₁(x)=1/(1−fₙ(x)); find f₂₀₀₀(2000).
- Full formal statement: `NRICHRationalCycle.answer : f 2000 2000 = 2000`. The additional theorems `f_defined`, `cycle`, and `every_third` prove that all iterates are defined for real x≠0,1 and fₙ₊₃(x)=fₙ(x), f₃ₖ₊₂(x)=x.
- Proof: the Möbius transformation g(x)=1/(1−x) never maps a valid input to 0 or 1. Compute g²(x)=(x−1)/x and g³(x)=x. Induction yields the period and the requested value because 2000=3·666+2.
- Search evidence: “Lean theorem prover And so on NRICH f2000 recurrence GitHub” returned NRICH educational pages but no indexed proof; “site:github.com nrich f_2000 Lean 4” returned no results.

## 4. CSMC 2025 B3 — Complement convolution of sequences

- Source: University of Waterloo CEMC, [2025 Canadian Senior Mathematics Contest, B3](https://cemc.uwaterloo.ca/sites/default/files/documents/2026/2025CSMC.html) and [official solutions](https://cemc.uwaterloo.ca/sites/default/files/documents/2026/2025CSMCSolution.html).
- Mathematical statement: for sequences b,c of reals with c₁=1 and cₙ=∑ₖ₌₁ⁿ⁻¹ bₖcₙ₋ₖ, compute c₂,c₃,c₄ when bₙ=2ⁿ⁻¹; prove that geometric b implies a constant ratio recurrence for c from the third term; if b is arithmetic and c₂₀₂₅=3, c₂₀₂₆=0, c₂₀₂₇=−3, c₂₀₂₈=3, determine b₂₀₂₅.
- Full formal statements: `CSMC2025B3.part_a`, `part_b`, `part_c` respectively give (1,3,9), existence of t, and −6075. Zero-based b,c indices in Lean are mathematically equivalent to source indices after subtracting one; the convolution sums in reverse order over the same pairs.
- Proof: split off the last term of the convolution with Finset.sum_range_succ; a geometric b gives first-order recurrence with ratio b₁+r. For arithmetic b, subtract two consecutive first differences to cancel aligned coefficients and obtain cₙ−2cₙ₋₁+cₙ₋₂=b₁cₙ₋₁+(b₂−2b₁)cₙ₋₂. Apply twice to the four specified observations and solve for b₁=−3,b₂=−6; induction on the arithmetic sequence gives b₂₀₂₅=−6075.
- Search evidence: “Lean 4 formalized 2025 CSMC complement sequence b c theorem GitHub” surfaced contest source and conventional solutions, not Lean code; “site:github.com CSMC2025 lean complement” returned no results.

## Verification (2026-12-26)

Each of the four source files passed a fresh compile with Lean 4.19.0 and mathlib4 v4.19.0. The initial compile found two issues (a sum binder unification ambiguity and the noncomputable real-valued recurrence); these were corrected. Then each entire file was recompiled under `set_option autoImplicit false` into a fresh temporary .olean. A separate fifth temporary checker imported all four compiled modules and printed every final statement and its axiom dependencies; transcript is provided as `CheckSequences.log`. The four corresponding per-file logs were also retained.

All final proofs use only Lean's standard `propext`, `Classical.choice`, and `Quot.sound` (or subsets). COMC2018C1.part_a uses no axioms. No `sorryAx`, provisional proof, custom axiom, or native decision procedure is used. A static source scan found no proof-hole/axiom declarations. Also searched the pinned mathlib source and documentation for exact contest IDs, publisher name and problem titles, finding no exact matches. These checks establish local compilation and faithful mathematical encoding, not global novelty.


---

# Geometry and analytic geometry tranche

All four statements below are newly encoded from publicly available contest problems and independently proved here. The underlying mathematical results are known; "no existing formal proof found" means a limited public-index search, not a proof of priority or a claim of a new mathematical theorem. No source problem prose is copied verbatim in the Lean files; the problem definitions and mathematical conditions are represented directly.

## G1 — Euclid 2026, Q5(b), parabola and square

- Statement source: https://cemc.uwaterloo.ca/sites/default/files/documents/2026/2026EuclidContest.html (5(b))
- Official mathematical solution (cross-check): https://cemc.uwaterloo.ca/sites/default/files/documents/2026/2026EuclidSolution.html (5(b))
- File: `Euclid2026Q5b.lean`
- Target: a square with top vertices on the x-axis and bottom vertices on y=x²−4 has area 24−√320. `SquareConfig` encodes the horizontal and vertical sides and both incidences, requires positive height, and allows either ordering of the horizontal coordinates. `square_exists` separately exhibits a valid configuration. `square_area_radical` proves the required radical form.
- Proof idea: both lower y-coordinates are equal, so the two distinct x-coordinates are additive inverses; use the equality of side lengths to derive a quadratic in the height, select the positive root.
- Novelty screening query: `"Euclid" "2026" "x^2-4" "Lean" square parabola formal proof GitHub`. Search returned contest/problem-bank material but no matching checked Lean proof.

## G2 — Euclid 2026, Q8(a), tangent-circle area

- Statement source: https://cemc.uwaterloo.ca/sites/default/files/documents/2026/2026EuclidContest.html (8(a))
- Official solution (cross-check): https://cemc.uwaterloo.ca/sites/default/files/documents/2026/2026EuclidSolution.html (8(a))
- File: `Euclid2026Q8a.lean`
- Target: radius 2; A,B and U,V are pairs of opposite circle points; AC is tangent at A; C is exterior, U lies between B and C; BU=2UC. Prove area(CUV)=4√2/3. Coordinates are relative to the center, leaving orientation arbitrary; tangent is perpendicularity to the radius, and the segment relation is an affine parameter in [0,1] with the squared-distance ratio. `tangent_config_exists` certifies a concrete realizable set of hypotheses.
- Proof idea: derive t=2/3, use circle radius and tangent dot product to derive normSq C=12, obtain determinant square 32 using the standard two-dimensional determinant/dot product identity, compute area.
- Novelty screening query: `"2026 Euclid" "triangle CUV" Lean formalization GitHub`. Search surfaced the statement, official solution, and interactive geometry lab, no corresponding checked formal proof.

## G3 — Euclid 2026, Q9(b), isosceles shapes

- Statement source: https://cemc.uwaterloo.ca/sites/default/files/documents/2026/2026EuclidContest.html (9(b))
- Official solution (cross-check): https://cemc.uwaterloo.ca/sites/default/files/documents/2026/2026EuclidSolution.html (9(b))
- File: `Euclid2026Q9b.lean`
- Target: among any three isosceles triangles having the same prescribed area and positive perimeter, at least two are congruent. This is the at-most-two assertion. `Shape` is an exact side-length/altitude model of a nondegenerate isosceles triangle up to Euclidean congruence. The Pythagorean equation and positive altitude are precisely realizability conditions; the area and perimeter are defined explicitly.
- Proof idea: for base b and perimeter P the squared-area identity is b²(P²−2Pb)=16A². If three distinct positive bases satisfy it, differences of the identities imply P=2(x+y+z). Substitution then implies xy+xz+yz=0, contradicted by positivity. Equality of bases implies equality of equal-side lengths by the perimeter.
- Novelty screening query: `"2026 Euclid" "non-congruent isosceles triangles" Lean formalization GitHub`. Public search returned contest text/solutions and ordinary problem resources, no matching formal proof.

## G4 — Euclid 2024, Q5(b), maximizing the intercept gap

- Statement source: https://cemc.uwaterloo.ca/sites/default/files/documents/2024/2024EuclidContest.html (5(b))
- Official solution (cross-check): https://cemc.uwaterloo.ca/sites/default/files/documents/2024/2024EuclidSolution.html (5(b))
- File: `Euclid2024Q5b.lean`
- Target: for the parabola y=x²−4tx+5t²−6t with distinct real x-intercepts x<y, the largest separation is 6 and is achieved precisely at t=3. `max_gap_attained` exhibits x=3 and y=9 at t=3.
- Proof idea: subtract the two equations to derive x+y=4t, then derive (y−x)²+4(t−3)²=36. This simultaneously yields the universal bound and unique maximizing t.
- Novelty screening query: `"2024 Euclid" "5t" "intercepts" Lean mathlib GitHub`. Indexed results included ordinary solutions and irrelevant mathlib pages, not a matching Lean proof.

## Build and debug verification

Lean 4.19.0, mathlib v4.19.0 (c44e0c8ee63ca166450922a373c7409c5d26b00b), 2026-12-26. Invoked `lake env lean <absolute-file-path>` from the pinned Mathlib checkout with the Lean 4.19.0 toolchain.

The first complete pass uncovered two executable-code generation issues for real-valued area definitions involving division; corrected these definitions with `noncomputable` (not an axiom or proof shortcut). The second complete pass finished with exit code 0 for all four files, with no errors and no warnings. All eight printed final theorem dependencies are exactly `[propext, Classical.choice, Quot.sound]`. No `sorry`, custom axioms, or `native_decide`; all proof terms were elaborated and accepted by Lean. Separate per-file logs accompany these modules.



---

# Discrete mathematics and combinatorics (three verified formalizations)

All three statements below are mathematical restatements of public competition problems. 
Their natural-language solutions are known; this work formalizes the complete answers
in Lean 4. The question sources are the competition organizers' official documents. 
Searches on 2026-12-26 for exact contest/year identifiers, characteristic words, 
“Lean”, “Lean 4”, “formal proof”, and GitHub-domain results did not locate previous 
Lean proofs of these three exact contest statements. The Mathlib 4.19.0 checkout
(`Mathlib`, `Archive`, `Counterexamples`) was also searched for contest
identifiers. These are reasonable negative search observations, not claims of
mathematical discovery, a comprehensive literature review, or first-ever Lean code.

| File | Formal answer | Source |
|---|---|---|
| `CJMO2026J1.lean`, `CJMO2026J1.solution` | Minimum 285 | Canadian Junior Mathematical Olympiad (2026), J1, [official solutions, page 1](https://cms.math.ca/wp-content/uploads/2026/04/CJMO2026-solutions.pdf#page=1) |
| `CJMO2026J3.lean`, `CJMO2026J3.solution` | Lattice-weight sum 0 | Canadian Junior Mathematical Olympiad (2026), J3, [official solutions, page 3](https://cms.math.ca/wp-content/uploads/2026/04/CJMO2026-solutions.pdf#page=3) |
| `Euclid2026Q8B.lean`, `Euclid2026Q8B.solution` | Exactly k in {399,401,402,404} | University of Waterloo 2026 Euclid Contest, 8(b), [official paper](https://cemc.uwaterloo.ca/sites/default/files/documents/2026/2026EuclidContest.html) |

## Statement correspondence and proof idea

### CJMO 2026 J1
If (a,b,c) are pairwise distinct positive integers with (a+b+c=29), 
then (a^2+b^2+c^2 ≥ 285); equality is attainable (8,10,11). The two
conclusions give both the lower bound and its attainment. Lean works over 
the integers, imposing strict positivity. If the value were smaller, the
three shifted squares ((a-10)^2,(b-10)^2,(c-10)^2) would sum to at most
4. Each variable would be in the interval [8,12]; the remaining finite
cases are closed by integer arithmetic.

### CJMO 2026 J3
For coprime natural numbers (a,b ≥ 2), let
(S={(x,y) ∈ ℤ^2 : x>0, y>0, bx+ay<ab}).
Then the sum over (S) of ((a-2x)(b-2y)) is zero. Positive integer
coordinates may equivalently be represented by natural numbers. The
enclosing grid (1 ≤  x<a,1 ≤  y<b) contains the entire interior.
Its total weight vanishes under vertical reflection, which negates the
weight. Coprimality excludes integral points on the slanted hypotenuse in
that grid. Central reflection is a bijection between its two open halves
and preserves the weight. The complete interior sum is thus zero.

### Euclid 2026 8(b)
Classify all positive integers (k) for which there are precisely 100
distinct (up to congruence) triangles with positive integral side lengths,
one side (k), total perimeter (3k), and one obtuse angle.
A nondecreasing side triple uniquely represents one congruence class (SSS).
The positivity, triangle condition and obtuse condition are represented
by (0<a ≤  b ≤  c), (c<a+b) and (a^2+b^2<c^2), respectively.
These are exactly the standard side-length conditions via triangle
inequality and the cosine law. The finite set containing all such
triples is explicitly defined; Lean proves that each has middle side
(k), and a two-sided bijection with side triples ((k-t,k,k+t))
for integer parameters (k<4t) and (2t<k).
The cardinality is that of a finite interval, which Lean reduces to
integer arithmetic.

## Negative-search evidence

The exact search queries were:

- `"CJMO 2026" "J1" "Lean" mathematics formal proof OR github`
- `"CJMO 2026" "J3" "Lean" lattice sum formalization`
- `site:github.com lean "CJMO2026" OR "CJMO 2026" "285"`
- `site:github.com lean "CJMO2026" OR "CJMO 2026" "lattice"`
- `"CJMO 2026" "Lean 4"`
- `"2026 Euclid" "obtuse" "Lean" triangles 399 401 402 404 github`
- `site:github.com lean "Euclid2026" OR "2026 Euclid" "399" "404" triangle`
- `"2026 Euclid Contest" "Lean 4"`

Returned results were unrelated (Mathlib review queue generic geometry,
card grading, generic machine formalization/LeanGeo papers); no exact
problem formalization appeared. The local search found no contest-name
identifiers in the Mathlib, Archive, or Counterexamples source directories.
The search may miss private repositories, unindexed code, or different
formal statements; absence of results does not prove novelty.

## Verification

Lean 4.19.0; mathlib4 v4.19.0 (commit c44e0c8ee63ca166450922a373c7409c5d26b00b). All three files were run twice after debugging. The clean recheck produced:

```text
'CJMO2026J1.solution' depends on axioms: [propext, Classical.choice, Quot.sound]
EXIT_CODE=0
'CJMO2026J3.solution' depends on axioms: [propext, Classical.choice, Quot.sound]
EXIT_CODE=0
'Euclid2026Q8B.solution' depends on axioms: [propext, Classical.choice, Quot.sound]
EXIT_CODE=0
```

All three use only standard Lean axioms; no `sorryAx`, no custom axioms, no `native_decide`.
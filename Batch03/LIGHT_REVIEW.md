# Batch 03 — independent lightweight review

Review scope: compare headline statements and assumptions to cited source, inspect author screening evidence and compare prior project indexes, spot-check high-risk public matches, confirm compile logs and `#print axioms`. No claim of exhaustive global novelty / peer review. Public **exact Lean declarations even if unproved** are conservatively excluded. Ordinary mathematical prerequisites, general library lemmas and non-identical related results are not exclusions. The root performs an additional actual integrated build.

## Contest questions — source and statement checked

Geometry/probability group (each corresponds to the official CEMC Euclid sheet, geometric or finite translations are disclosed in the group manifest). Final author logs all exit zero, standard axioms only:

| File | Independent check |
|---|---|
| Euclid2018Q8b.lean | 250-by-h rotation bounding dimensions 718 & 250, derived h=1375 and witness. |
| Euclid2019Q6b.lean | Positive trapezoid lengths in geometric progression; diagonal dot-product statement. |
| Euclid2019Q10c.lean | Convolution p,q, extreme equal positive probabilities vs central one, coordinate equality. |
| Euclid2021Q7a.lean | Three green/four red, both seen before repeat = first two distinct, 24/42. |
| Euclid2023Q5b.lean | Side constraints via cosine/sine rules, a=24, b=15, geometric witnesses. |
| Euclid2023Q6a.lean | Eleven equal-height strips, alternating triangle-area increments, 770 →420. |
| Euclid2023Q7a.lean | Three red/six blue; fixed first red and third blue, last two blue 20/42. |
| Euclid2024Q9b.lean | Nine unit steps endpoint +3, even changes, 42 paths. |
| Euclid2025Q5a.lean | Codes 1..40 distinct incl20/30, b smallest; exhaustive member iff and no duplicates, 76. |
| Euclid2025Q6a.lean | Twelve equally spaced points, unordered triples, equilateral counted once, 52. |

Number/algebra group, official Swiss MO and Mathematical Reflections problem PDFs. Author manifest and verification output inspected: ten exit zero, only standard axioms; excluded S731 not counted.

| File | Independent check |
|---|---|
| SwissMO2021N2.lean | n≥2, all divisors d>1 satisfy stated divisibility iff n prime. |
| SwissMO2022N1.lean | m positive, p prime, p²+pm=m³ iff p=m=2. |
| SwissMO2022N2.lean | Positive d and n, d∣n, n+1∣d²+d+1 ⇒ quotient=1. |
| SwissMO2023N1.lean | Direct PDF vector text confirms self-exponents p^p+q^q (search OCR misleadingly gave crossed powers); value 3 iff, positive expression justifies natural domain. |
| MR2026J721.lean | Real ab+bc+ca=3, cubic equation, two possible sums and witnesses. |
| MR2026J722.lean | Positivity, 11a+5b+c≤24, reciprocal inequality. |
| MR2026J724.lean | Positivity, correct product cubic inequality. |
| MR2026J727.lean | Real equation system, both roots verified. |
| MR2026J730.lean | Nonnegative variables plus 4x+3y+z=1, min/max with attaining triples. |
| MR2026J735.lean | Exact ordered condition a≥b≥1≥c>0, sum3; reciprocal vs squares. Related Workbook Plus 33169 lacks ordering and is false; not exact. |

## Axiom studies — statement and scope

Explicit structure hypotheses; results are conditional deductions and checked finite/integer models, NOT proofs of independent foundational axioms. Public prior-art screen reviewed. Final group manifest checked; all twenty files are in the root integration checkout, with strict independent root logs reporting only standard Lean axioms.

| File | Independent check |
|---|---|
| ArmstrongDependency.lean | Abstract dependency reflexivity/augmentation/transitivity, union and pseudotransitivity and row-agreement model. Public FDClosure.lean in danielhz/MultiViewIdentifiability related, no exact abstract rules found. |
| BCHAlgebra.lean | BCH self, antisymmetry, exchange; derive right-zero rather than assume it; integer model. |
| BHAlgebra.lean | Three BH axioms; concrete 4-element zero-order nontransitivity. |
| ComparativeProbability.lean | Full event algebra, total/transitive ordering, null minimum and cancellation; inclusion ⇒ preference; Boolean model. |
| ContactAlgebra.lean | Powerset contact axioms restricted honestly; monotonicity in both coordinates and overlap model. |
| DisjointUnionChoice.lean | Disjoint-union consistency, contraction `alpha`, model; do not claim unproved expansion. |
| FuzzyMinMetric.lean | George–Veeramani min t-norm special case, positive-time monotonicity, model. |
| GMetric.lean | Standard symmetric triple-distance + rectangle inequality, induced pair metric properties and model. |
| MetricLike.lean | Self-distance bound and finite failure of partial-metric inequality. |
| ModularMetric.lean | Finite real-valued modular metric hypotheses, time antitonicity, discrete model. |
| Pocset.lean | Reflexive antisymmetric partial order with order-reversing involution, greatest element and coherent chosen side upward; proper axiom not falsely claimed derived. |
| PossibilityMeasure.lean | Two-valued specialization explicitly disclosed, finite maxitive unions, dual minitivity, monotonicity. |
| QAlgebra.lean | Self/right-zero/exchange, consequences and integer model. |
| RectangularMetric.lean | Four-point rectangle condition with nonvacuous distinctness, ordinary triangle false. |
| Semiorder.lean | Scott–Suppes interval and semitransitivity, transitivity/incomparability witness. |
| TernarySemigroup.lean | Three-slot associativity, fixed middle binary associative retract, Boolean model. |
| ToleranceRoughSets.lean | Reflexive symmetric tolerance, upper/lower adjunction, concrete non-idempotence. |
| TrellisOrder.lean | Reflexive antisymmetric relation plus meet/join universal properties, nontransitive three-cycle. |
| TwoMetric.lean | Gähler tetrahedron, separation axiom, anchored degeneracy and finite witness. |
| WeakBCCAlgebra.lean | Exact weak-BCC axioms, induced order transitivity and monotonicity, integer model. |

## Analysis theorems — statement and scope

Final analysis manifest and root strict logs checked; all ten files pass. The three convexity results additionally include direct equality-at-equal identities, as in the source. Source Nesbitt PDF and Mărghidanu PDF also inspected directly.

| File | Independent check |
|---|---|
| AndoCubic.lean | Direct Shi–Wu article Eq.1.1: polynomial and all cyclic equality cases, unrestricted real t. |
| ShiWuDegreeSeven.lean | Direct PDF Lemma 1 Eq.3.2: symmetric polynomial degree seven with x,y,z≥0. |
| ChesneauTituSupplement.lean | JCSAM 2026 issue 2 paper 05, Thm3.1, positive variables denominators and 1/2. |
| ChesneauTwoParameter4.lean | JCSAM issue 2 paper08 *Thm2.4*, not Thm2.3; source label corrected. |
| ChesneauConvexCyclic.lean | Direct Earthline PDF Thm2.1, Jensen cyclic weights. |
| ChesneauConvexComposition.lean | Direct Earthline PDF Thm4.1, convex monotone g, nested Jensen form. |
| ChesneauConvexAdjacent.lean | Direct Earthline PDF Thm4.2, adjacent pair composition and factor2. |
| ChesneauNesbittExponential.lean | JCSAM Thm2.1, b,c>0 and x≥0, exponential/power inequality. |
| ChesneauNesbittArctan.lean | JCSAM Thm2.2, b,c>0 and x≥0, arctangent bound. |
| MarghidanuPowerMonotonicity.lean | Positive a,b,c, ordered nonnegative powers, coordinatewise ratio-sum monotonicity. |

## Exclusions / corrections (not counted)

- ApartnessSpace: exact existing proof `indist_equivalence` in dbccpage/19L57G1, lean4/Derivation/Apartness.lean; https://github-wiki-see.page/m/dbccpage/19L57G1/wiki/textbook_u56_sameness_earned_from_difference .
- ArgumentationStable: conservatively removed by author for public Lean ArgBench Dung framework, https://ptal.github.io/papers/jilin-wang-winter2026.pdf#page=5 .
- MR2026S731: Lean Workbook 13609 / Lean Workbook Plus 58579 exact statements; author moved to excluded directory.
- PrincessRosesTwo / PrincessRosesThree: exact wanted declarations in ATLAS `WantedExt/GameTheory/PrincessAndRosesWanted.lean` L151/L161; https://trough.jackmccarthy.org/roadmap/atlas/applied-mathematics/game-theory/combinatorial-games/part-02/index.html lines 1269–1292.
- SpoofLehmerExponents / SpoofLehmerObstruction: wanted declarations in `WantedExt/NumberTheory/SpoofLehmerFactorizationWanted.lean` L202/L212; same source results, https://trough.jackmccarthy.org/roadmap/atlas/algebra-number-theory/number-theory/part-01/arithmetic-functions/perfect-numbers/index.html lines 2047–2070. Further multiplier bound also has related wanted declarations L247/L289.
- SemigroupGeneratorInterval / SemigroupConductorBound: exact intended lemmas in `WantedExt/NumberTheory/NumericalSemigroupsKthPowersWanted.lean` L42/L92; https://trough.jackmccarthy.org/roadmap/atlas/algebra-number-theory/number-theory/part-01/numerical-semigroups/index.html lines 711–713, 748–750.
- Swiss2023N1 was briefly flagged for search OCR ambiguity then cleared by direct PDF vector text.
- ChesneauTwoParameter4 source theorem number corrected before integration.
- DisjointUnionChoice and Pocset head-comment scope refinements applied by author.
- StanescuSingularDeterminant: root found stronger existing public Lean statement; candidate not counted.
- DucciPredecessor: conservatively excluded for related public Ducci/CorK alternating-sum-kernel formalizations at https://github.com/karlesmarin/formalizations; exact predecessor statement not established.
- Discrete author's CruxMA389 draft is duplicative of the separately selected number-team formalization and not counted twice. MA388 is verified but nonselected; MA348 and MA374 are nonselected drafts. The original-source-identifier novelty checks for accepted MA346/MA347/MA364 are documented in the final discrete manifest.

## Discrete group

Five accepted supplemental journal problems. Directly compared with official Crux PDFs Vol.52 issues 7, 8 and 9; all five root logs contain only standard axioms. Problem-source results, not new research-paper claims.

| File | Independent check |
|---|---|
| Crux5168.lean | Official issue7 #5168, all real functions satisfying half f(2xy−1)+f(x)f(y)=4xy−1; iff f(x)=−2x², no unstated regularity. |
| Crux5177.lean | Issue8 #5177, n≥2, nonnegative arrays; exact arbitrary-length two-sequence product inequality and 2^n−1 coefficient. |
| CruxMA389.lean | Issue8 MA389, three-digit n, reversed numeric m (may have leading zero), unequal and both sum/difference divisible by7; six ordered pairs including 700→7 and 770→77. |
| Crux5182EulerLine.lean | Issue9 #5182, line-coordinate translation of perpendicular-bisector intersections, exact distance iff equal O/H heights or nine-point-center zero height. Nondegenerate intersections and coincident-center extension explicitly disclosed. |
| Crux5189TrigEquation.lean | Issue9 #5189, strict domain (−π/4,π/4), exact equation and unique −π/12; both denominators addressed. |

Five additional journal problem-results: source statements checked on official PDFs, including published solution/original provenance when supplied. These are educational mathematical conclusions, **not** claims of research-paper theorem novelty.

| File | Independent check |
|---|---|
| CruxMA346.lean | Vol.51(10) MA346; also Vol.49(2) MA185; original Nordic Mathematical Contest 2015 Problem 2. Both 101-times alternatives included, classification exactly permutations of (2,101,103), positivity/prime hypotheses. |
| CruxMA347.lean | Vol.51(10) MA347, solution Vol.52(5), Peter’s Problem 2025 #13. Twenty sweets game has exact legal move and finite losing-position recurrence, unique opening take5. |
| CruxMA364.lean | Vol.52(3) MA364, official solution Vol.52(8); origin WFNMC First International Conference Problem41. Positive sorted block sides, no-painted + two-painted − one-painted=1991; thin case separated; exact three triples. Counting translation is explained in the module. |
| CruxMA373.lean | Vol.52(5) MA373, 15-second alternating horizontal/vertical turns; signed unit leg lists and length parity give multiple of four, separate impossibility of mid-leg return. |
| CruxMA375.lean | Vol.52(5) MA375, cube face permutation 1–6, four possible views of top plus adjacent pair, sums 9/14/15 imply bottom=2; witness included. |


## Final mechanical review reconciliation

60 checklist rows correspond one-for-one to the 60 integrated Lean source files, with no extra or missing row. All 60 independent root strict compile logs inspected; 112 printed declaration dependency records contain only propext, Classical.choice, Quot.sound or report no axioms. No logged errors, warnings, sorryAx, or Lean.ofReduceBool. Root confirmed the integrated 141-module build passed. No claim of exhaustive prior-art search; this lightweight review does not replace a mathematical peer review.

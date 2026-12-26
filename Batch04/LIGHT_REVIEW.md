# Batch 04 — independent lightweight review (final)

Compare source mathematical claims and precise Lean scope; cross-check the authors' bounded public prior-art searches, including exact publicly posted unproved Lean declarations and direct stronger equivalents. Check root strict compile output and dependency reports. This is an educational student project, not proof of global novelty or a mathematical peer review.

## Contest geometry/combinatorics — source-checked final sources

| File | Source/result check |
|---|---|
| Euclid2015Q5a.lean | Official CEMC Q5(a), right-isosceles geometry with DB=9, EC=8; length 29, both quadratic roots resolved by domain. |
| Euclid2015Q8a.lean | Q8(a), circle x²+y²=25, parabola y=x²/k−5; three intersections, integral triangle area iff k=1,2,5,8,9. |
| Euclid2015Q8b.lean | Q8(b), isosceles triangle two tangent circles ratio (2a+b)/(2a−b); positive radius and b<2a; coordinate translation disclosed. |
| Euclid2016Q6b.lean | Q6(b), positive arithmetic-progression side lengths of right triangle, one side60; three areas 2400,1350,864 with witnesses. |
| Euclid2016Q8a.lean | Q8(a), parallelogram perpendicular feet AE=20 AF=32 cos(EAF)=1/3; exact quadrilateral area 302√2, witness. |
| Euclid2016Q9a.lean | Q9(a), ten binary letters, forbid contiguous ABBA; finite enumeration 631. |
| Euclid2016Q9b.lean | Q9(b), square diagonal split x,y,z with angle EDF45°, dot-product exact relation and y²=x²+z². |
| Euclid2017Q5b.lean | Q5(b), A(1,2), B(11,2), C(k,6); right triangle iff k∈{1,3,9,11}. |
| Euclid2017Q9a.lean | Q9(a) specifically four permutations (not Q9c n=200); average pairwise adjacent absolute differences 10/3. |
| Euclid2018Q7a.lean | Q7(a), 8 people including three triplets in four two-person canoes; none paired together probability4/7, finite triple-seat count. |

Official sources CEMC contest HTML pages for 2015–18; 2017 accessible under https://cemc.uwaterloo.ca/sites/default/files/documents/2025/2017EuclidContest.html .

## Contest number/algebra — source-checked final sources

| File | Source/result check |
|---|---|
| SwissMO2017Z1.lean | Official 2017 preliminary PDF Z1, positive pairs with lcm−gcd=mn/5; cross-multiplied equation valid and gcd≤lcm; two ordered pairs 4 and20. |
| SwissMO2017Z2.lean | Same paper Z2, positive a,b, expression (3a²+b)/(3ab+a) integer; natural value1 (positive rational numerator and denominator). |
| Austrian2024PreliminaryP1.lean | Real parameter a,b with b≠0, f(a f(x)+f(y))=bx+f(y); official ZWF2024 P1 matches; iff a=b and f(x)=x+c with (1+a)c=0. |
| SwissMO2019N1.lean | 2019 official N1, ab+2=a³+2b, complete positive-pair classification. |
| SwissMO2019N2.lean | 2019 official N2, n≥2, smallest prime factor k and divisor d, n=k²+d² iff n=8 or20. |
| SwissMO2024FinalQ6.lean | 2024 final6, real f, product inequality all x,y and one strict instance, uniform sign conclusion. |
| SwissMO2025FinalQ2.lean | 2025 final2, positive-domain/range function equation with min, iff f(x)=c/x for c>0; real-domain extension ignored outside positive arguments. |
| Austrian2026RegionalP4.lean | Regional4 two parts: infinitely many **distinct** square integers 3^k+3^n with positive exponents, no squares 7^k+7^n. |
| Austrian2026PreliminaryP1.lean | Preliminary1 n-th root nested from 2 to n, correct recursive base and step, bound strictly <2. |
| Austrian2026FinalP4.lean | Official BWF2026 solution final4: f(f(x)+y)=αx+f(x+f(f(y))); parameter iff α∈{0,2}, witnesses and no need to classify all f (source asks parameters). |

Direct Swiss PDF downloads from https://imosuisse.github.io/files/exams/second-round-YYYY-english.pdf and final-round equivalents; ÖMO official 2026 source/solution PDFs checked for regional4 and preliminary1.

## High-risk public prior-art exclusions / disclosures (not counted)

- Crux MA341 candidate: weak ballot counting 5:4 case is special case of mathlib's general ballot/Dyck word enumeration `Archive/Wiedijk100Theorems/BallotProblem.lean` and `Mathlib/Combinatorics/Enumerative/DyckWord.lean` (`card_dyckWord_semilength_eq_catalan`). Excluded.
- Crux MA339 candidate: Lean Workbook Plus 70034 (combined dataset index127355) contains exact same sum through 480 as a 641-numerator rational identity; original numerator-divisibility conclusion follows from identity and prime/divisor argument. Excluded.
- ChesneauGapQuadraticCycle unadorned inequality already in Workbook Plus 81200 (index138521); ChesneauGapWeightedCycle unadorned inequality already in Workbook 7721. Exact full gap identities and equality characterizations are stronger new targets, not claims of novelty for previously stated inequalities. InverseCube relates to IMO1995 P2 with abc=1. Author notified to disclose.
- SwissMO2018N2: author excluded exact original natural-language question and Lean declaration `lean_workbook_plus_13163` (combined index70484), despite its unproved status. Replaced with Austrian2024PreliminaryP1.
- LConvexSet and MConvexSet candidate topics: public Prove2Me DCA book formalization already has Murota exchange and L-convex lattice/translation framework, general numbered theorems: https://prove2.me/collections/discrete-convex-analysis and https://prove2.me/missions/Discrete_Convex_Analysis_XX%3A_Integral_Convexity_of_L-Convex_Sets . Excluded to avoid already-formalized framework.

## Analysis journal results — source-checked final sources

| File | Source/result check |
|---|---|
| XuShaferFinkLemma3.lean | Xu–Sun–Chen 2026 Lemma3: strict domain 0<x<√15/4, all three original inequalities (15)–(17) exact coefficients. |
| XuShaferFinkLemma4.lean | Same paper Lemma4, polynomial 5t⁴³−218t³⁰+720t¹⁷−455t¹³−52; textbook typo “negative on [0,1] and G(1)=0” corrected to strict t<1 plus endpoint G(1)=0. |
| ChesneauGapInverseCube.lean | Earthline 2026 Prop3.3; complete gap identity, positive variables, inequality and equality iff; distinct from normalized IMO1995 P2. |
| ChesneauGapWeightedCycle.lean | Earthline Prop3.4; exact positive square gap for weighted cyclic fractions, iff a=b=c; base inequality already Workbook 7721. |
| ChesneauGapQuadraticCycle.lean | Earthline Prop3.7; exact squared gap identity and equality iff a=b=c; base inequality already Workbook Plus 81200. |
| KyriakisLogArctan.lean | EJMAA 2025 Thm2.8 Eq8, x≥0, 2x(x−arctan x)≤x² log(1+x²). |
| MarghidanuMeanMonotone.lean | RMM 2024 Prop4, binary weighted-square-root mean continuous on [0,1], monotone left half and antitone right half. |
| MarghidanuCyclicPowerMean.lean | Same paper Thm7 Eq15, positive n and natural m≥2, nonnegative entries and weights sum1; cyclic average intermediate between arithmetic and power means. |
| RenTwoWeightLogConvex.lean | JIA 2026 paper64 Thm2.3(i)(ii), both ranges and exact weighted terms; x>0 or x>1/2 and y≤1 as in source; 0^0 at y=1 uses Lean totalization (continuous value1 for fixed x<1; corner x=y=1 not a joint continuous extension). |
| BatinetuSitaruAnastaseProduct.lean | RMM 2022 Ji Chen revisited Eq5, positive parameters and variables; 3/4 product-square coefficient, exact RHS. |

Source PDFs/primary publisher HTML inspected for all ten. Full exact statements, not merely a special case, except explicitly disclosed endpoint correction.
- Additional review during batch04 found batch03 MărghidanuPowerMonotonicity nearly same existing Workbook Plus 58162 (index115483). Reported to root to explicitly mark the older result as known-learning record, not claim it as newly screened.
- CruxMA370: exact earlier declaration lean_workbook_plus_57403 (index114724), omitted and replaced by MA369.
- ApproachSpace and CoherentLowerPrevision candidates removed conservatively: pre-existing related formalisations https://topologybyexample.com/lean/OpenProblems/Solutions/TbeOp4642.html (approach convergence framework, alternative representation) and https://mathdiscoveries.org/results/coherent-prevision-choquet-gap (finite credal-set lower prevision). No claim of an exact match for the candidate's particular abstract axiom consequences.
- PrimeEventStructure: existing event-structure framework and configurations in LeanPool EventStructures.EventStructure, EventStructures.Conf, vikraman/event-structures project. https://trough.jackmccarthy.org/roadmap/lean-pool/part-02/68-computer-science/part-01/index.html . Conservatively removed.

## Specialized axiom-system studies — scope and consequence checks

Structures state assumptions explicitly. Verified consequences and models/countermodels do not prove arbitrary axioms themselves. Finite-chain/total-operation/one-dimensional specializations are identified honestly.

| File | Independent check |
|---|---|
| CoveringRoughSets.lean | Cover blocks are nonempty and cover universe; contained-block lower approximation is idempotent; nonpartition cover counterexample to intersection preservation. Distinct from Batch03 tolerance relation. |
| DNAlgebra.lean | Three ternary identities of distributive nearlattice; join section idempotence and Boolean witness. |
| Directoid.lean | Commutative meet-directoid idempotence, weak associativity; induced directed order transitivity/antisymmetry, Boolean model. |
| DiscreteNullnorm.lean | Finite-chain associative commutative isotone nullnorm, absorbing element and endpoint laws; mixed-quadrant saturation/unique absorber, Fin3 witness. |
| EffectQuantale.lean | Total-operation binary join semilattice and monoid with distributivity; induced order and sequencing monotonicity; model. |
| EhresmannSemigroup.lean | Explicit commutative idempotent projection subset and star/plus laws; least-projection characterization and model. |
| FuzzyImplication.lean | Unit-square fuzzy implication boundedness, mixed monotonicity and endpoint values; boundary consequences and complement-contraposition. |
| IdempotentAggregation.lean | Finite-chain monotone, idempotent binary aggregation with endpoint laws; internality and pointwise composition closure. |
| ImplicationAlgebra.lean | Abbott contraction, quasi-commutativity, exchange; repeated implication identities and Boolean truth operation. Related Equational Theories discussion, no exact three-axiom result identified. |
| InformationExtraction.lean | One extraction operator of commutative idempotent combination, absorption and combination law; constants/idempotence/monotonicity. |
| JumpSystemOneDim.lean | One-dimensional specialization of two-step jump axiom; no double gap between feasible integers, even-integer model. |
| LeftRestrictionSemigroup.lean | Four restriction identities on associative product, projection idempotence and closure; Boolean witness. |
| LocalitySemigroup.lean | Pairwise-independent tuples, closed local product and local associativity; grouped independence and fourfold reassociation, total operation only encodes legal local domains. |
| OrthogonalitySpace.lean | Symmetric irreflexive relation; extensive double perpendicular, triple-perp equality and disjointness, Boolean model. Distinct from inner-product space orthogonality. |
| OverlapGrouping.lean | Unit-square overlap symmetry/bounds, monotonicity, continuity; complement dual grouping boundary iff and monotonicity. |
| PseudoKUAlgebra.lean | Two operations with matching zero-defined order and pseudo-KU laws; reflexivity/transitivity, antitonicity and mixed exchange. |
| Semihypergroup.lean | Nonempty relational hyperproduct, relational associativity; lifted set-product associativity and nonemptiness. |
| SubtractionAlgebra.lean | Three Abbott subtraction identities, triple subtraction reduction and Boolean set-difference witness. |
| TwoMonotoneCapacity.lean | Normalized monotonic supermodular capacity, conjugation by complement gives monotone 2-alternating dual. |
| VagueSet.lean | Truth/falsity evidence with t,f≥0 and t+f≤1; nonempty membership interval, complement/union closure and pointwise De Morgan. |

## Discrete and algebraic journal problem-results

These are mathematical results independently proved from educational journal problems, not a claim to have produced novel research theorems. Original contest reprints identified where available.

| File | Independent check |
|---|---|
| CruxMA312.lean | Crux 51(3) MA312, integer x,y satisfying 1+x+x²+x³+x⁴=y⁴; exactly x=0,−1 and y=±1. |
| CruxMA313.lean | Crux MA313, USAMTS 1998–99 Round3; 3×3 permutation of 1–9, row/column/diagonal sums all divisible by9 force center divisible by3, explicit valid center6 arrangement. |
| CruxMA314.lean | Crux MA314, USAMTS 2000–01 Round1; five-digit N and 2N cover digits0..9, minimum 13485; complete bounded exclusion and witness. |
| CruxMA321.lean | Crux 51(10) MA321 Daniel Rasmussen, nonzero coprime integers; a²+b² divides a²b+ab²+ab iff a+b+1=0. Exact source and local corpus checked. |
| CruxMA343.lean | Crux 52(4) published MA343 solution, original Peter's Problem2025 #5. Positive a,b,c,d with a^b c^d=2025 give min sum14 and witness 3,4,5,2. |
| CruxMA351.lean | Crux 52(6) MA351 published solution, Leningrad source. Nine cities unique nearest-neighbor choice; symmetry and strict comparisons suffice for collision. |
| CruxMA352.lean | Crux 52(6) MA352 published solution, Leningrad1995 P5. Circular 27 points, black separation at least3; white equilateral triple via cyclic index offsets9,18. |
| CruxMA368.lean | Crux 52(4) MA368, n=2m balls, three sampled without replacement; arithmetic-progression favorable triples m(m−1) and exact probability 3/[2(2m−1)] for m≥2. |
| CruxMA369.lean | Crux 52(4) MA369, simultaneous common ratio/difference r, first terms1 and2, fourth arithmetic equals sum third/fourth geometric; iff r=1 or −1±√2/2. |
| CruxMA380.lean | Crux 52(6) MA380, sequences selected 1..8, second larger first, each later greater than sum preceding two, length≥3; exhaustive membership and count25. |

## Additional replacement for the previously flagged older near-match

| File | Independent check |
|---|---|
| Crux5169.lean | Crux 52(7) #5169, Tatsunori Irie; n≥3, bounded real x_i; max mean(x)+√Σ x_i(1−x_i) = (1+√(n+1))/2, attained by all x_i=(1+1/√(n+1))/2. Separately verified source and full bound/attainment. This replaces the novelty-count slot of the previously public near-match, not an extra batch-04 novelty claim. |

## Final mechanical reconciliation

The 61 checklist rows exactly match the 61 integrated Batch04 source files (60 current targets plus one replacement of an older prior-art match). The integrated 202-module project build completed successfully. All 61 files' checked declaration reports were inspected: 60 individual root logs and the integrated MA314 build output, corroborated by the byte-identical author's individual MA314 verification. Total 121 printed dependency records, consisting only of propext, Classical.choice, Quot.sound or no axioms. No logged proof errors, warnings, sorryAx, or Lean.ofReduceBool in those verified records. This light review and bounded screening do not guarantee global novelty or replace academic peer review.

Final additional check: MA314 was also independently recompiled successfully under `-DwarningAsError=true` after the earlier parallel resource-limited attempt (standard axioms only). Thus all 61 final source files have successful root strict checks as well as the successful full build.

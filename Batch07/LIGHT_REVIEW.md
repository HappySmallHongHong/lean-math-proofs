# Batch 07 independent lightweight review (complete)

Baseline public main 7da710f: 322 main modules, 3 separate errata companions, 6 documented errata; Apache-2.0 code licensing and source attribution distinct. Screening includes full canonical Lean Workbook/Plus (140214 records), pinned Mathlib, miniF2F, ProofNet, CompFiles, existing project modules and previous exclusions, targeted searches in public Lean sources including Pith/Formal Papers, ATLAS/Trough, Linglib, trureturing, and original competition identifiers. This is a bounded search, not a claim of exhaustive or world-first proof.

## Number/algebra contest modules

| Module | Source and statement fidelity | Public prior-art screening |
| --- | --- | --- |
| BMO2010R1Q2 | UKMT 2010/11 Q2, integer s>6 and hole side 0<x<6, remaining volume and surface area equality. | No precise declaration found in complete targeted corpus; original UKMT ID scan negative. |
| BMO2011R1Q1 | UKMT 2011/12 Q1, all signed integers, square n²+20n+11; iff 35 or −55. | No precise declaration found. |
| BMO2011R1Q4 | UKMT 2011/12 Q4, two bag states and moves, both doubling and tripling variants and finite reachability. | No precise declaration found. |
| BMO2012R1Q4 | UKMT 2012/13 Q4, positive n, simultaneous integer squares 12n−119 and 75n−539; iff 12 or 20. | Distinctive constants search found only unrelated polynomial. |
| BMO2013R1Q3 | UKMT 2013/14 Q3, base-ten string of 3^2013 copies of digit 3, largest power of 3 dividing it. | Distinctive digit/exponent search found unrelated recurrence. |
| BMO2015R1Q1 | UKMT 2015/16 Q1, 731 inclusive days, d+1 books and floor(d/14)+1 shelves, exact divisibility days count 89. | No precise declaration found. |
| BMO2015R1Q3 | UKMT 2015/16 Q3, real quadratic A≠0 and Fibonacci consecutive segments start at arbitrary nonnegative indices; upper bound four and explicit witness. | No precise declaration found. |
| BMO2016R1Q2 | UKMT 2016/17 Q2, positive y, product of max bracket functions equation; both roots 1/40 and 8/125. | Several unrelated max expressions; no precise match. |
| BMO2016R1Q3 | UKMT 2016/17 Q3, positive m,n, n²−6n=m²+m−10; iff m=1 and n=2 or 4. | No precise declaration found. |
| BMO2017R1Q1 | UKMT 2017/18 Q1, sums of remainders dividing 365/366 by each positive divisor candidate up to the number; exact difference 13. | No precise declaration found. |

Initial exclusions: BMO2012R1Q3 (Workbook Plus75008 precise); BMO2010R1Q1 (Plus3621 partial same target); alternate 2014 Q2/Q4 prior matches excluded.

## Discrete journal problems (not peer-reviewed research theorems)

| Module | Source and statement fidelity | Public prior-art screening |
| --- | --- | --- |
| CruxMA289 | Crux 50(8) p390, 51(3) p110 diagram and exact eight face equations, distinct 1..10, smallest-four product 168. Originally AMC 2020 Senior P26, also Junior paper. | No precise public Lean match in corpus/name screening. |
| CruxMA291 | Crux 50(9) p433, two original and modified jellybean conditional proportions 4/11 and 1/2, two reds and half blues removed, total 44. | No precise match. |
| CruxMA293 | Crux 50(9) p433, 3×3 ring 8 blank squares adjacency along shared sides, all digits 1..8 once, adjacent gcd1 count 576. | Three canonical keyword hits unrelated to ring. |
| CruxMA294 | Crux 50(9) p433, integer x exterior 2x+6, interior ax+b with positive integers a,b and sum29, regular polygon n=12, diagonals54. | No precise match. |
| CruxMA295 | Crux 50(9) p433, ordered positive triples a+b+c+gcd(a,b,c)=18; finite enumeration with completeness and soundness and count144. | No precise match. |
| CruxMA296 | Crux 50(10) p493, nonzero signed integers reciprocal sum zero implies pair with common divisor>1; parity proof strengthens to divisor2. | No precise match. |
| CruxMA297 | Crux 50(10) p493, iterative adjacent absolute differences starting permutation of all 1..2012, maximal final value2010. | No precise match. |
| CruxMA298 | Crux 50(10) p493, legal steps x→x−2 or 2x within 1..10, arbitrary finite walks allowing revisits cannot visit all squares. | No precise match. |
| CruxMA308 | Crux 51(2), 46656 six-digit tuples 1..6 with repetitions, rank2018 in increasing numeric order. | No precise match. |
| CruxMA327 | Crux 51(6) p260 / 52(1) p12, BC Secondary School Contest 2016 Senior Final B Q5; positive p,q,r, at least two primes, reciprocal identity; exact triples (2,2,1),(3,6,2),(6,3,2). | No precise match in reciprocal/prime search. |

## Analysis journal results

| Module | Source and statement fidelity | Public prior-art screening |
| --- | --- | --- |
| AndrusenkoConvexBernoulli | MIA 28(2025), DOI 10.7153/mia-2025-28-09, Thm7 p141: generalized convex-function Bernoulli iff for α>1, f(0)=b(0)=1, g(0)=0, convexity. Proves stronger convex domain containing zero, g not required nonnegative. | No precise matching Lean source; ordinary Bernoulli and convexity Mathlib lemmas are dependencies. |
| PhungNestedConvexRatios | MIA 28(2025), DOI 10.7153/mia-2025-28-04, Thm2.1 p61, Eq2.1 and2.2 both directions after source-direction repair. | No precise matching source, general secant monotonicity Mathlib used. |
| BakheradNestedMeansSchwarz | JMI 19(2025), DOI 10.7153/jmi-2025-19-43, Thm1 p687 Eq15, arbitrary three means satisfy nested Cauchy-Schwarz refinement over complex inner product space. | No precise matching result; standard Cauchy-Schwarz only. |
| BakheradRootMeansSchwarz | Same JMI article Thm3 p690–691, main general three-means formula with square-root products, zero endpoints included (specific weighted Corollary Eq26 not counted separately). | No precise matching result. |
| MinculeteInnerTriangleGap | MIA 22(2019), DOI 10.7153/mia-2019-22-78, Thms1+2 and combined Eq2.7 p1140, real inner product, Cauchy-Schwarz defect bounded by max-norm times triangle/reverse-triangle defects. | No precise claim found. |
| KusamaRamanujanApproximation | JMI 19(2025), DOI10.7153/jmi-2025-19-32, Thm4 p518: 1/x−2e^(−x)/(x(x+2))<1/(x+6/π²) for 0<x≤13/100, exact strict comparison. | No precise matching result. |
| TamHienNegativeAczelDefect | JMI 18(2024), DOI10.7153/jmi-2024-18-02, Prop1 pp29–30, positive matrix entries, negative exponents and positive column defect imply negative product defect; at least one remaining row/column (stronger than source m≥2). | No precise matching result. |
| ChesneauSigmoidSignConvex | AMSJ14(2025), DOI10.37418/amsj.14.4.5, Thm3.2 pp410–411, sigmoid composed with convex nonpositive or concave nonnegative g; explicitly convex domain and inclusive sign. | No precise matching source. |
| ChesneauSigmoidLogHarmonicConcave | Same source Thm3.3–3.4 p411, concave g implies log of sigmoid concave and reciprocal convex (harmonic concavity), arbitrary convex domain. | No precise matching source. |
| ChesneauSigmoidShiftRatio | Same source Thm3.9 pp413–414, global concave g implies antitone shifted ratio σ(x+1)/σ(x). | No precise matching source. |

## Geometry and other CIMC contest problems

All CEMC official question identifiers and source formulas checked; coordinate, movement and finite counting encodings are stated as mathematical reductions, not full synthetic geometry or probability-space formalizations.

| Module | Source and statement fidelity | Public prior-art screening |
| --- | --- | --- |
| CIMC2021B2c | CEMC 2021 B2(c), common tangent line, externally tangent circles radii25 and16; smaller interior tangent circle radius400/81; coordinate squared-distance conditions and witness. | No precise match. |
| CIMC2022B2c | CEMC 2022 B2(c), axis intercept lines 2mx+y=4m and 7nx+4y=28n; 100≤m<n, area2022 iff 7n−2m=1011, two witnesses. | No precise match. |
| CIMC2022B3c | CEMC 2022 B3(c), independent integer minute departure times 0..59; 2km path, speeds x∈(5,15) and15; equal positions including endpoints probability13/200 iff 10<x≤120/11. | No precise match. |
| CIMC2023B2d | CEMC 2023 B2(d), decimal reverse-digit sums of positive four-digit integers with nonzero endpoint digits; count distinct four-digit outputs, not input multiplicities. | No precise match. |
| CIMC2024A5 | CEMC 2024 A5, 95×7 table row (5,r), five adjacent sums, exactly five occurrences of a two-digit integer, five valid values. | No precise match. |
| CIMC2024A6 | CEMC 2024 A6, uniformly random labelling eight positions on four labelled diameters; perfect-matching reduction, event one endpoint mult3 other mult2, 87/105=29/35. | No precise match. |
| CIMC2024B1c | CEMC 2024 B1(c), horizontal QS dividing P,Q,R,S into two triangles, coordinates as given, positive integer c=20; actual geometric division has P,R on opposite sides. | No precise match. |
| CIMC2024B2d | CEMC 2024 B2(d), positive integer (r,j,w) distances at speeds12,8,4 with total5h; exact index-pair classification and finite count. | No precise match. |
| CIMC2025A6 | CEMC 2025 A6, positive real x; n∈1..2025 attainable floor2x+floor3x+floor5x+floor7x via explicit residue criterion. | No precise match. |
| CIMC2025B2d | CEMC 2025 B2(d), length10 lists terminated first 3 or consecutive 2s; no forbidden event in first9 and terminal symbol classification, count123. | No precise match. |

## Axiom studies

The listed axioms are structures with explicit operations and law fields, not new global Lean axioms. Concrete models and consequences are checked against source scope.

| Module | Source and mathematical scope | Public prior-art screening |
| --- | --- | --- |
| AlgebraicPlausibilityMeasure | Halpern–Hitchcock Definition3.1, partially ordered bounded plausibility values; Alg1–4 with disjoint-event addition and nested-event multiplication domains, admissible distributivity and non-bottom cancellation. | No precise matching Lean framework. |
| CauchyStructureSpace | Keller Cauchy structure on proper filters, point filters, refinement and intersection of meshing filters; transitivity of induced equivalence. | No precise prior Lean general Cauchy structure; existing uniform-space Cauchy filters are a special case. |
| ConvexModularSpace | Musielak–Orlicz finite-valued real convex modular, nonnegative/separating/symmetric/convex, contraction and square witness not homogeneous. | No precise matching framework. |
| ConvexSemilattice | Convex combinations at strict probability weights plus join-semilattice and distributive law; monotonicity in semilattice order. | No precise matching Lean framework; order-convex subsemilattices are different. |
| DAlgebra | Neggers–Jun–Kim, three subtraction-like equations/antisymmetry; induced relation least element, nontransitive finite witness. | No precise matching Lean class. |
| FrequencySquare | Positive common symbol frequencies in all rows and columns of finite square; global symbol count and coverage. | No precise matching Lean general frequency-square class. |
| FuzzySoftTopology | Fixed parameter set and universe, membership grades in complete lattice (generalizing scalar fuzzy topology); bottom/top, finite intersection and arbitrary union, interior largest open below and meet-idempotence. | No precise matching fuzzy-soft Lean framework. |
| GeneralizedUltrametric | Priess-Crampe–Ribenboim, distance in arbitrary partially ordered set with bottom, equal-radius balls coincide on intersection. | Existing ordinary ultrametrics are special; reactor semantics search did not reveal a precise Lean non-chain framework. |
| ImplicationZroupoid | Sankappanavar extended implication algebra with distinguished zero and two defining identities; involutive subvariety left identity 0′, explicit noninvolutive 3-element witness. | Pith enumeration mention and equational-theories unrelated; no precise matching Lean class. |
| PlanarTernaryRing | Normalized projective/affine coordinatization ternary ring, identities plus existence/uniqueness of solutions; intercept and slope cancellation. | Existing incidence planes do not constitute exact Lean PTR class. |
| PopperConditionalProbability | Brickhill–Horsten §1.1 source axioms stated on event subsets (normal probability or exceptional constant1 conditions, chain and equivalence of mutually certain conditions); point-supported model. | No precise matching Lean Popper function, ordinary conditional probability in Mathlib distinct. |
| PseudoBEAlgebra | Pseudo-BE all five equations: two operations with diagonal/top/left, exchange and agreement at unit; nonantisymmetric model. | No precise matching Lean framework; previously published pseudo-KU stronger. |
| QuasiProximity | Lambrinos near-relation with union laws, self nearness and far-separation, arbitrary relation rather than induced filter comparison; closure idempotent and asymmetric model. | TBE SameQuasiProximity is equivalence of induced filter relations; no exact axiomatic arbitrary near-relation framework found. |
| ShilkretIntegralAxioms | Greco–Rindone characterization specialized to two nonnegative criteria: aggregation monotonicity/idempotence/comonotonic maxitivity/multiplicative homogeneity, exact indicator representation. | No precise matching Lean class. |
| SubtractionSemigroup | Kim–Roh–Yon subtraction-algebra laws plus associative multiplication and two distributive laws, meet compatibility. | No precise matching Lean framework. |
| SugenoIntegralAxioms | Two-criterion bounded-chain ordinal integral, monotonicity, min-homogeneity, comonotone maxitivity and idempotent normalized functional (equivalent two-criterion variant), indicator representation with scope stated. | No precise matching Lean class; AI scorers use Sugeno in Python only. |
| TernaryQuasigroup | Smith ternary operation with unique solvability in each argument; cancellation and bijections, nonassociative witness. | Prior Lean semiheap/heap is a different structure, no precise ternary quasigroup class found. |
| TransitFunction | Changat et al. endpoint, symmetry and singleton idempotence; induced convexity closed under intersections/directed unions. | No precise matching arbitrary transit function class. |
| TwoGraph | Seidel symmetric triple predicate with four-set parity, reconstruction relative to base vertex. | Related Seidel matrix results and graph classification existence, no precise matching two-graph axiomatization found. |
| WeaklyModularGraph | Bandelt–Chepoi graph metric geodesic descent and triangle/quadrangle conditions; triangle-free layer distinction. | No precise matching Lean class. |

Candidate screening exclusions: QuasiUniformSpace, exact public Lean IsQuasiUniformity and model in https://topologybyexample.com/lean/OpenProblems/RecentProgress2.html (also Mizar UNIFORM2); BNAlgebra equivalent to 0-commutative BF (published Batch05, equivalence source https://www.mdpi.com/2227-7390/8/10/1779). QiLogarithmicHarmonicGap conservatively excluded due related Workbook strict logarithmic lower formula and known logarithmic/geometric mean result (not an exact match for the full chain). MA273 exact canonical Plus4532,33090,77845; MA318 omitted because strict kernel run terminated exit137, not due to prior art. Axiom candidate exclusions: Gaussoid, prior public Lean-certified rules at https://elimashehu.github.io/ and https://5.gaussoids.de/ ; GroupDivisibleDesign, uniform cross-group λ=1 Lean class at https://the-omega-institute.github.io/trureturing-mdbook/Blueprint/D5/S3/Combinatorics/Hamming/ConstantPowerCooling/GroupDivisibleDesign.html ; Semiheap, prior public 2019 Lean3 class/instance proof in Zulip https://leanprover-community.github.io/archive/stream/113489-new-members/topic/noob.20question%28s%29.html . GainGraph balance/switching public general quiver criterion https://the-omega-institute.github.io/trureturing-mdbook/Library/ConceptDynamics/zaslavsky1989biased.html .

## Separate errata review

Rădulescu et al. (2012), DOI 10.7153/MIA-15-16, p207, Theorem 3.5 prints ψ:ℕ→ℕ, despite logarithm quotient and decimal values in Table 2. Exact proof 5<ψ(1)<6 from rational powers (8/5)^5<13<(8/5)^6, so not natural; corrected positive real codomain verified. This is a minor notation/codomain issue, not a refutation of main inequalities. Standalone `RadulescuPsiCodomain` has three standard-axiom records and is not counted in the 60 main modules. No claim that authors have confirmed this correction.

Crux MA294, published solution Crux 51(4) p169: rejected a=9 branch prints x=13, x+3=16, though preceding equation x=143/(a+2)+1 gives x=14, x+3=17. Correct arithmetic 11·(13−1)=132 not143, and 11·(14−1)=143; 17∤180, so final54 diagonals unaffected. Independent strict companion CruxMA294Typo proves local correction, no new main module.

Chesneau (2025), DOI10.37418/amsj.14.4.5, Thm3.1 p410 asserts subadditivity on all real inputs. Its condition holds strictly everywhere for g(t)=−t² but σ(2)+σ(−2)=2/(1+exp4)<1/2=σ(0), violating even nonstrict subadditivity. Def2.1 p407 uses strict inequalities; corrected scope explicitly nonstrict same-sign half-axes, separate nonnegative and nonpositive inputs, not opposite signs or strict conclusion. Root companion ChesneauSigmoidSubadditivity has four standard-axiom reports for condition, counterexample, and both corrections. These claims are independently verified, not author-endorsed.

Provenance: all modules are original Lean proofs of publicly cited mathematical statements/structures, with short restated mathematical formulas/definitions rather than reproduced source prose, source PDFs not included, and no unlicensed third-party Lean files copied into selected modules. Project Apache-2.0 applies to project-generated code; it does not relicense referenced articles or Mathlib. This is a light mathematical/provenance check, not a legal guarantee.

## Final mechanical evidence

All 60 selected module filenames match exactly 60 review table rows and all 60 current file digests match the independent root strict audit SHA-256 records. There are 157 explicit declaration-level axiom dependency reports (axiom_studies: 73, problems_geometry: 32, problems_number: 10, theorems_analysis: 11, theorems_discrete: 31); reported dependencies are absent or limited to propext, Classical.choice and Quot.sound, with no error, warning, sorryAx or Lean.ofReduceBool in selected logs. Standalone errata companions are separate; total integrated project-build evidence is maintained by the root.

Final integration note: PlanarTernaryRing had a source-citation-only comment correction to the primary Van Maldeghem lecture text. The changed file was recompiled under strict warnings-as-errors, its digest updated, and the aggregate library rebuilt successfully; theorem statements and proofs are unchanged.

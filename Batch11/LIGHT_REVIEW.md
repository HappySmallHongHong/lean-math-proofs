# Batch 11 — independent lightweight review (final)

Baseline 562 main modules at bf04d78, bounded public Lean search including exact declarations even if unproved/wanted, fixed local corpus, earlier exclusions. Only final selected files count.

Early exclusions: horizontal Niebrzydowski tribracket exact public Lean formalization (https://lefttosolve.com/p/arxiv-2308.11005) includes horizontal divisions and Reidemeister III conditions. Not counted. Kemeny distance is also known as Kendall tau distance; alias must be screened, not just exact Kemeny name.

## Independent errata

Jekl–Rebenda DOI10.3390/axioms15060389, publisher §5 Corollary 4 (lines623–635), exact radical upper bound 8/[2(sqrt(C^(2s)+8)+C^s)], printed s≥1. y=3/4, x=39/64, s=4, A=13/16, C=25/16 yields (AC)^4>2, refuting equivalent positive-root inequality. Corrected sufficient range 0<s≤1 via valid Theorem5 and concavity, no claim of necessity. Companion proves root identity, equivalence, counterexample and full radical corrected bound. SHA 3ba5f01212cf7b114196d46d6b6d968d21dd276b8f98eea2658f858574723d3b matches strict independent log, four standard dependency reports. Not counted in main modules.

## Number/algebra (accepted)

| Module | Source/scope | Public prior screen |
|---|---|---|
| CSMC2013A5 | CEMC 2013 A5 consecutive distinct four digits, divisible3, finite count66. | No precise match. |
| CSMC2013A6 | CEMC 2013 A6 max(60,min(x,y))=min(max(60,x),y) iff y≥60; bounded count4100. | No precise match. |
| CSMC2013B1d | CEMC 2013 B1(d), two height-two and four height-four columns per 20-locker bank; column sum never2013. | No precise match. |
| CSMC2013B3bc | CEMC 2013 B3(b,c), A→B at distance m and B→A at distance n, impossible(1,2), existence preserved by positive dilation. | No precise match. |
| CSMC2014B3b | CEMC 2014 B3(b), integer x²−3⌊x⌋ on floor n interval exactly n²−3n..n²−n for positive n. | No precise match. |
| CSMC2015B2d | CEMC 2015 B2(d), nonzero coefficients rational involution with both domain holes, c=−a iff. | No precise match. |
| CSMC2015B3b | CEMC 2015 B3(b), b recurrence for a_n=n, b_n=1 at 1,6,21,66,201,606,1821 below2015. | No precise match. |
| CSMC2016B1 | CEMC 2016 B1, four-digit palindrome exact coverage, sorted gaps 11 or110, 90 total, gap mean8998/89. | No precise match. |
| CSMC2017B3b | CEMC 2017 B3(b), g1=2, g(g(n)+m)=n+g(m) impossible on positive inputs. Batch10 reserve not counted then. | No precise match. |
| CSMC2018A4 | CEMC 2018 A4, (10^(2n)−1)/(3(10^n+1)) digits all3, sum567 iff n189. | No precise match. |

## Geometry/contest (accepted)

| Module | Source/scope | Public prior screen |
|---|---|---|
| Fermat2020Q11 | CEMC 2020 Q11 grid occupied cells balanced rows/cols, minimum relocated X=2 by two row deficits, arbitrary legal move-list lower bound and two legal moves witness. | No precise match. |
| Fermat2020Q17 | CEMC 2020 Q17 right triangle PQ5, area30, QR12 PR13, altitude60/13; exact model. | No precise match. |
| Fermat2020Q18 | CEMC 2020 Q18 four-team six-game points, per-game 2 or3, reachable totals12..18. | No precise match. |
| Fermat2020Q20 | CEMC 2020 Q20 die dots2..7, uniformly remove one then independently roll; 78/162=13/27 odd. | No precise match. |
| Fermat2020Q21 | CEMC 2020 Q21 center36, diameter product2592, distinct outer labels, normalized five factor pairs of72, max total176. | No precise match. |
| Fermat2020Q25 | CEMC 2020 Q25 three independent uniform [0,1], both differences with x abs<1/2; actual clipped-interval Lebesgue measure and product slice, cross-section volume integral7/12 with uniform/Fubini model explicitly stated. | No precise match. |
| Fermat2021Q17 | CEMC 2021 Q17 nine distinct positive ints, two smallest sum10, two largest44, maximal mean16. | No precise match. |
| Fermat2021Q18 | CEMC 2021 Q18 isosceles triangle semicircle diameters, fivefold total vs base; cosine1/√8. | No precise match. |
| Fermat2021Q22 | CEMC 2021 Q22 radius3 slant5 cone, paint height2, area ratio27/32 (numerator+denominator59). | No precise match. |
| Fermat2021Q23 | CEMC 2021 Q23 triangular dot figures width2^n, unshaded3^n, first shaded≥100000 n9, count111645. | No precise match. |

Fermat2020Q24 excluded for stronger exact public Descartes theorem in MetaMathlibExt/Trough.

## Discrete journal problems (accepted)

| Module | Source/scope | Public prior screen |
|---|---|---|
| CruxMA92 | Crux MA92, ARML2019 TeamP2, 8 students photos each pair once, size2 or3, minimum12. | No precise match. |
| CruxMA95 | Crux MA95, Blundon2019 Q3, mountain sum up to2019 and down =2019², smallest/largest prime factors3,673. | No precise match. |
| CruxMA102 | Crux MA102, Australian Math Trust AMC2014 Intermediate29, 337 match grid 2ab+a+b=337, distinct sides, total area704. | No precise match. |
| CruxMA103 | Crux MA103, AMC2014 Senior26/Junior30, hundreds + square tens + cube units equals number, max598. | No precise match. |
| CruxMA104 | Crux MA104, AMC2014 Senior25, tower starts2 and iterates power2, first exceeds1000^1000 is term5. | No precise match. |
| CruxMA105 | Crux MA105, AMC2014 Junior27, 18 equally spaced circle points, rectangle iff two full antipodal pairs, guarantee11. | No precise match. |
| CruxMA106 | Crux MA106, Cape Town Math Competition2012 grade12 Q27, sum 1+11+101+… up to 50 zeros, digit sum58. | No precise match. |
| CruxMA107 | Crux MA107, Cape Town2013 grade12 Q27, five-face painted cube, exactly52 two-red cubes, n8, unpainted252. | No precise match. |
| CruxMA108 | Crux MA108, Cape Town2013 grade12 Q29, also Revisiting MA108, positive a,b,c,d product sums38,34,43 imply total18. | No precise match. |
| CruxMA109 | Crux MA109, Cape Town2016 grade12 Q26, 10 tetrahedral arranged spheres, contact count24. | No precise match. |

Abi-Khuzam (2000) DOI10.7153/mia-03-43 p439 Proposition2, screenshot independently confirms nonnegative variables and printed equality iff all equal; (1,1,0) gives both4. Weighted-square identity/inequality valid; corrected equality iff all positive entries equal including zero boundaries, original iff correct strictly positive. Five root standard reports and SHA 373e5db207a1b53ea88bbe2ced0e5fcab3ccf83ac300f6a919736eee497127e1 verified. Not an author-issued corrigendum.

## Analysis journal results (accepted)

| Module | Source/scope | Public prior screen |
|---|---|---|
| AliBibiReflectedEndpointCap | DOI10.1186/s13660-025-03418-z Prop2.5 reflected endpoint cap f(x)+f(a+b−x), weighted h convex/concave and (sub/super) additive/multiplicative both directions. | No precise match. |
| BagulSinSinhRatioSymmetric | DOI10.7153/jmi-2022-16-83 Lemma4 p1248, τ=sin/sinh+sinh/sin strict increasing on (0,π/2). | No precise match. |
| JakseticFiniteZetaRatio | DOI10.7153/mia-2018-21-42 Thm11/Remark1 finite shifted zeta ratio ζ(s−1)/ζ(s) antitone for all real s; positive finite denominator. | No precise match. |
| JakseticZipfLogSubadditive | Same DOI Thm8 Eq21, scaled Zipf–Mandelbrot PMF submultiplicative in addition of positive exponents. | No precise match. |
| MatkovicResidualJensen | DOI10.7153/jmi-01-06 Thm1 Eq4, convex hull barycentric encoding, nonnegative weights and positive residual, vector-module extension. | No precise match. |
| MatkovicResidualJensenConverse | Same DOI Thm2 Eq7 both inequalities for positive remaining weights/means and residual in convex domain. | No precise match. |
| NikolovaTwoFunctionalChebyshev | DOI10.7153/mia-19-10 Thm1 Eq2.1, arbitrary two positive linear functionals on actual subspace, weighted similarly/oppositely ordered functions both directions. | No precise match. |
| NikolovaTwoFunctionalGruss | Same DOI Thm8 Eq3.3 general two-functional covariance squared bound, all needed product memberships incl squared terms. | No precise match. |
| UmeExponentialPair | DOI10.7153/mia-05-69 Lemma1 p693, positive real exponentials under product lower bound and coefficient assumptions, strict lower bound1. | No precise match. |
| WitkowskiSeiffertBijection | DOI10.7153/jmi-09-83 Thm2.1 Eq8 exact Seiffert functions vs homogeneous symmetric means and strictness, maps inverse on domains. | No precise Lean match. |

BagulSinSinhJordan excluded as duplicate earlier Batch08.

## Axiom studies (accepted)

| Module | Source/scope | Public prior screen |
|---|---|---|
| Bikei | Young–Nelson Def3.1, involutory biquandle two binary operations and exchange identities, finite non-kei model. | LeftToSolve mo348055 is an open record explicitly without Lean statement; no exact bikei framework found. |
| ClusteringQualityMeasure | Ackerman–Ben-David NeurIPS2008 core CQM scale/consistency/richness for nontrivial partitions, dissimilarity not necessarily metric. Binary separated-score model with unique optimum per nontrivial partition. | Distinct from Kleinberg clustering functions; no exact CQM Lean match. |
| ConditionalCSet | Panicker–Krishna–Bhaduri Def2.1/Prop2.8 heterogeneous pointed action, test-algebra laws and eight action laws, derived conditional identities and model. | Distinct from homogeneous C-algebra; no precise match. |
| FlowAlgebra | Terepeta Def3.1 bottom join-semilattice with monotone monoid product, need not be strict/distributive; concrete model. | Ordinary semiring not equivalent, no precise match. |
| FoulisSemigroup | Foulis/Baer *-semigroup, right annihilator generated by self-adjoint idempotent; uniqueness and finite model. | No exact generic Lean match. |
| GuzmanSquierCAlgebra | Panicker et al Def1.11 seven C-algebra short-circuit equations, three values model. | McCarthy-algebra alias screened, no precise match. |
| InversiveCirclePlane | Günaltılı–Akça–Olgun p86 I1–I3 finite circle subset, unique triple join/tangent and richness; order2 five-point triple family. | Inversive geometry Descartes proof distinct from abstract incidence plane. No precise match. |
| LogicalInconsistencyMeasure | Thimm survey §2 Hunter–Konieczny four finite-valued postulates for finite formula sets/satisfaction, binary inconsistency indicator. | No precise match. |
| MinkowskiCirclePlane | DOI10.1007/s00010-024-01056-2 §1 two parallel coordinates, projection, triple join, tangency and richness; finite concrete model. | No precise match. |
| OrientedBondle | Symmetry13(6)919 Def2–3 all quandle, singquandle and bondle equations, corrected affine field model. | No precise Lean match; ordinary quandles and prior tribracket distinct. |
| Orthogroupoid | Bonzio–Chajda–Ledda Def4 orthogonal groupoid, involution and orthogonality identities, derive idempotence, antitonicity, left absorption. | No precise match. |
| PlonkaPartitionOperation | Bergman–Failing Thm3.3 P1–P5 specialization binary signature, equivalence/congruence, concrete model. | No precise match. |
| RobinsonDissimilarity | DOI10.1137/22M1494348 ordered Robinson dissimilarity, nested distance max bound and model. | No precise match. |
| SequentialEffectAlgebra | Gudder–Greechie Def4.7 S1–5 sequential product atop partial addition effect algebra, finite model. | Prior abstract effect algebra/test space distinct; no precise generic sequential framework. |
| SynapticAlgebra | Foulis–Pulmannová SA1–8 commutative whole-enveloping specialization, Archimedean/order-unit norms, commutant conditions automatic. Real model. | No precise match; ordered algebra generic infrastructure not same framework. |
| TacticalDecomposition | Finite point/block partitions with regular incidence fibers, Def1.9 Soft-Groups and Soft-Planes; double count and model. | Distinct from tactical configuration, no precise match. |
| TernaryMengerAlgebra | Nongmanee–Leeratanavalee Mathematics9(2021)553 Def1/Prop1 rank≥2, two vector arguments and superassociativity identities; ternary diagonal associativity and model. | Distinct from Batch02 ordinary Menger rank2 composition and Batch05 metric. |
| TriadInconsistencyIndex | Csató DOI10.1007/s10479-019-03312-0 IIP/HTA/SI in log coordinates, normal form reduction and model, not full characterization. | No precise match. |
| UnaryQuantifierFuzzification | Glöckner unary two-element-base restriction arity-preserving DFS Z1/2/3/5, Bernoulli blend model for all four subsets. | No precise match; explicit not full multi-arity DFS. |
| WDistance | Kada–Suzuki–Takahashi w-distance nonnegative triangle, lower semicontinuity, small-distance compatibility to ambient metric, nonmetric model. | No precise match; generic metric structure distinct. |

Exclude Laguerre plane exact public Lean L1–L4 axioms (https://aixiv.online/abs/2612.09797), concordance (corrram), weak-compatible split (related AFTD), Kemeny strict distance (Kendall tau alias in FormalConjectures/Arxiv/2303.02349/PerfectPermutationCodes.lean), tribracket as above. Not counted.

Bondle source §3 (https://www.mdpi.com/2073-8994/13/6/919) Examples1 and2 independently checked directly HTML lines291–324. Example1 α=2, β=γ=0 mod5 gives violation of Eq1 at (0,1,0): LHS 4, RHS0; sufficient repair β+γ=1 for any field with α≠0 and R3=x, not necessary in all rings. Example2 α=1 mod5 trivial quandle permits arbitrary R3; m=2 satisfies Eqs6–9 but m(m−1)=2≠0. This refutes necessity only in printed universal iff; sufficient condition not refuted. Both counterexamples/repair checked within OrientedBondle main module, not two extra main counts.

Companion BondleAffineConditions independently checked strict SHA 0dc4cd68ec9a53564d5fa22c3a56b04f7a389ce993a58727dd09c08ef2fd86a1 and five standard reports. Exact field-scope iff with α≠0: Example1 (α−1)(β+γ−1)=0, Example2 (α−1)m(m−1)=0. Nontrivial α≠1 simplifies exactly; no composite-modulus necessity claim. Example1 product condition explicitly in proof of arXiv2009.07950 Lemma4.2 and later statement arXiv2612.24216v1 Example4.2, independently confirmed. Not claimed novel mathematical discovery.

## Final independent audit

All 60 selected module names match staged repo, source files, root SHA256 records and individual strict logs. 153 standard dependency reports (theorems_analysis: 10, axiom_studies: 69, problems_number: 15, theorems_discrete: 22, problems_geometry: 37). Allowed dependencies only propext, Classical.choice, Quot.sound or no axioms. No warnings/errors, sorry/admit/custom axiom/native_decide/Lean.ofReduceBool observed. Three standalone companions (14 reports), four separate errata entries, no additional main count. Independently authored source restatements and proofs, no extensive copied third-party prose/code. Exact publicly declared/wanted and conservatively related candidates excluded; bounded search, not guaranteed worldwide novelty.

Integrated main project: 622 modules, build completed successfully (EXIT=0, 3496 jobs); root independently checked final outcome.

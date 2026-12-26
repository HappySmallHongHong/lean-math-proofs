# Batch 08 — independent lightweight review (complete)

Baseline public main 20ab066eb943d9f02041762ab735950d4c841fd0: 382 main modules. Screen against existing modules and exclusions, pinned Mathlib, canonical Workbook/Plus (140214), miniF2F, ProofNet, CompFiles, and targeted public Lean declarations including unfinished/sorry/wanted in ATLAS/Trough, Formal Conjectures, Pith, Left to Solve, Tau Ceti, TBE and other sources. This is a bounded novelty screen, not a global first-proof guarantee. Source scopes are checked against actual Lean statements and independently rerun root audit hashes/logs; mathematical statements restated with attribution, not copyrighted source prose reproduced.

## Number theory and algebra contest problems

| Module | Source and statement fidelity | Public prior-art screening |
| --- | --- | --- |
| BMO2002R1Q1 | UKMT 2002/03 Round1 Q1, decimal expansion 34! with four unknown digits, exact iff (2,0,0,3), digit bounds. | Exact ordinary MSE and training datasets, no precise Lean declaration in targeted searches. |
| BMO2004R1Q1 | UKMT 2004/05 Round1 Q1, two whole-pound amounts, transfer £3 and £n, equality at n times and 3 times; feasible transfer amounts modeled, possible n=1,2,3,7. | No precise Lean match. |
| BMO2005R1Q1 | UKMT 2005/06 Round1 Q1, n>6 and n±1 prime imply 720 divides n²(n²+16); converse explicitly disproved. | No precise match. |
| BMO2006R1Q1 | UKMT 2006/07 Round1 Q1, four distinct ordered primes below100 dividing 3³²−2³², witnesses 5,13,17,97. | No precise match. |
| Euclid2025Q5b | CEMC 2025 Euclid Q5(b), arbitrary angles with 2−2cosθ,1+sinθ,2+2cosθ geometric sequence with nonzero ratio; exact iff sinθ=1 or−1/3; cosine range0,±2√2/3 with witnesses. | Canonical broad hits unrelated; no exact original-source/formula match. |
| BMO2007R2Q2 | UKMT 2006/07 Round2 Q2, infinitely many positive m,n s.t. (m+1)/n+(n+1)/m positive integer; unbounded m<n witnesses exact value3. | Formula searches found unrelated equations, no precise match. |
| BMO2008R2Q4 | UKMT 2007/08 Round2 Q4, infinitely many distinct positive x,y with x³+y² divides x²+y³; unbounded exact witnesses. | No precise match; similar denominator inequalities unrelated. |
| BMO2009R1Q1 | UKMT 2009/10 Round1 Q1, signed xyz satisfying square equation and x+y+z=4018, all four ordered triples. | Canonical numeric hits unrelated theorem names. |
| BMO2009R1Q6 | UKMT 2009/10 Round1 Q6, map (x,y)↦(x²+y,x+y²) uniquely determines integer coordinates when two outputs distinct. | No precise match. |
| Euclid2025Q7b | CEMC 2025 Euclid Q7(b), reserve independently reviewed Batch07 not previously counted; positive x,y because base10 logarithms, complete iff (20,5) or (1/5,1/20). | Canonical formula and official contest ID screening negative in previous review, no precise prior in baseline. |

Candidates excluded: BMO2008R1Q2 exact Workbook indices8508,133553,136742; BMO2003R1Q1 indices128187,132509; backup BMO2008R1Q4 index58824; BMO2004R1Q5 indices1525,7222,59172,87610 (all exact prior). BMO2006R1Q5 reserve exact Workbook/Plus indices5281,23271,27793,47066,47524,48548,82203,97488,97497,103973,105061,112129,130329; BMO2007R1Q2 excluded because strict verification did not complete, replaced by Euclid2025Q5b. Only selected modules counted.

## Geometry and other CIMC competition problems

| Module | Source and statement fidelity | Public prior-art screening |
| --- | --- | --- |
| CIMC2017A6 | Official 2017 A6, 2×3 grid R fixed top-middle, remaining R/S/T; seven adjacency comparisons filter, qualifying count225. | No precise corpus declaration found. |
| CIMC2018A5 | Official 2018 A5, P(1,1),Q(4,5), integer R bounded 0–10; determinant area6 iff five listed coordinate pairs. | No precise match. |
| CIMC2018B2d | Official 2018 B2(d), 10 black,18 gold, r≥3 red; three separate draws and two black+one gold probability ≥1/3000, exact rational event count and greatest r217. | No precise match. |
| CIMC2018B3c | Official 2018 B3(c), trapezoid base ratio3:4, positive integral side-segment ratio, sum2541; exact affine cross-section and four attainable lengths847,777,770,763. | No precise match. |
| CIMC2019A6 | Official 2019 A6, complementary circle sectors form two cones equal slant height, lateral-area ratio2:1; positive radii/heights algebraization gives volume ratio√10. | No precise match. |
| CIMC2019B2d | Official 2019 B2(d), 2×2 nonzero digit grid row+column 2-digit sums104; exact iff all six grids. | No precise match. |
| CIMC2019B3c | Official 2019 B3(c), tables 9,19,25 chocolate; maximal potential share with leftmost ties, deterministic integer recurrence, 2019th person left. | No precise match. |
| CIMC2020A6 | Official 2020 A6, 90-player complete round-robin score0/½/1; maximize scores≥54, exact upper bound71 and attainable score matrix. | No precise match; broad old-document keyword hits unrelated. |
| CIMC2020B2a3 | Official 2020 B2(a)(iii), equal-depth 80/45 base-area tanks at 4 volume/sec; physical feasible interval to B filling; depth96/25 and time216/5. | No precise match. |
| CIMC2020B2b | Official 2020 B2(b), tank C starts draining after 2s from496 at rate2; inverted pyramid D fills at rate1; all clipping regimes, equal volume at500/3 depth5. | No precise match. |

## Discrete journal problems

| Module | Source and statement fidelity | Public prior-art screening |
| --- | --- | --- |
| CruxMA175 | Crux 48(5) MA175, 1973 Ontario Senior Q10; consecutive odd primes, sum divisible by product of three primes counted with multiplicity. | No precise canonical/public match. |
| CruxMA217 | Crux 49(4) MA217, original WFNM Mathematics Competitions 34(1) p44; TWENTY+TWENTY=CRICKET impossible. Stronger impossibility uses only distinct T,E and digit bounds. | No precise match. |
| CruxMA218 | Crux 49(4) MA218, 1973 Ontario Senior Q6; sorted circular angles without antipodal pairs, eight suffice for at least three points strictly inside minor arc, smaller regular-seven subsets fail. | Canonical circle+antipodal search no precise match. |
| CruxMA225 | Crux 49(5) MA225, 2009 Kansas Collegiate Q2; labels A–F avoid paired neighbors, count192 distinguished vertices, 32 with rotations identified (published solution convention). | No precise match. |
| CruxMA232 | Crux 49(7) MA232; distinct three-digit number and reversal sums, nonzero ends, exact characterization and count170. | Four-digit prior modules not same three-digit source; no precise match. |
| CruxMA234 | Crux 49(7) MA234, Ed Barbeau; distinct positive fractions below half, one numerator can increase by 1 while total remains below1. | No precise match. |
| CruxMA236 | Crux 49(8) MA236, 2006 Indiana Collegiate P5; disjoint partition of multiplication-closed real set with ternary-closed parts, one is binary-closed; stronger arbitrary associative semigroup. | No precise match. |
| CruxMA237 | Crux 49(8) MA237, 1973 Waterloo Junior Q29; ordered signed integer triples with absolute product12, exact membership, count144. | Broad numeric hits unrelated. |
| CruxMA242 | Crux 49(9) MA242, 2000 BC Senior B Q3; 25 divides n!+1 iff n=4; 3-divisibility symmetry x+2y and y+2x also proved. | Broad factorial/modular hits unrelated; targeted symmetric form no precise match. |
| CruxMA249 | Crux 49(10) MA249, UKMT SMC2015 Q24; maximum20 distinct cards from 1–25 in row, neighboring gcd>1; concrete witness and upper bound. | No precise match. |

## Analysis journal results

| Module | Source and statement fidelity | Public prior-art screening |
| --- | --- | --- |
| AljawiArithmeticHarmonicMaximum | Aljawi–Feki–Furuichi DOI10.7153/jmi-2026-20-47 Prop2(iv), p789–790, t>0, weight v∈[0,1]; exact maximum of arithmetic-harmonic gap (√t−1)² and attaining weight. | Prior related ordinary means inequalities not exact maximum; none found. |
| BagulCusaSinhQuotient | DOI10.7153/jmi-2022-16-83 Thm7, p1253; 0<x<π/2, sin(x)/sinh(x)<(2+cos x)/(2+cosh x). | Formula scan no precise canonical match; no prior in project. |
| BagulJordanSinhQuotient | Same DOI Prop5, pp1252–1253; both strict bounds 1−x²/3<sin x/sinh x<1, exact source domain (proof allows broader positive domain). | Formula scan no precise canonical match. |
| DragomirRelativeConvexJensen | DOI10.7153/mia-2025-28-02 Thm1 Eq16–17 p26–27; finite nonnegative normalized weights, interior points, lower/upper relative convexity and right derivatives, both tangent bound chains. | General convex support lemmas imported but specific two-sided relative inequalities not found. |
| RezaeiDadipourSharpTriangle | DOI10.7153/mia-2020-23-89 Cor3, original Dadipour et al.2012; q>1, positive μ, finite arbitrary family in nontrivial real normed space, sharp iff of universal generalized triangle bound and coefficient rpow sum≤1. Explicit nontriviality needed for necessity. | Related ordinary norm/Jensen theorems not exact sharp coefficient characterization. |
| AljawiKantorovichWeightedLower | DOI10.7153/jmi-2026-20-47 Prop1 p787; weighted Kantorovich refinement Cv(t)^min(1−v,v) ≤ A_v(1,t)/t^v exactly for t>0,v∈[0,1]. | Related AM–GM and Kantorovich source results, no exact weighted target found. |
| BibiSuperquadraticSplit | DOI10.7153/mia-2023-26-28 Thm7 Eq6 p436–437; positive linear functional on submodule of real functions, nonnegative split functions sum1, positive denominators, membership and both superquadratic correction terms exact. | No precise functional split declaration found. |
| PericControlConcavity | DOI10.7153/jmi-2024-18-68 Example1 p1202; sqrt(x)+c*x^α concavity on [0,1] iff c≤1/(4α(α−1)), α>1,c>0. State sharp threshold by second-derivative interior and endpoint continuity. | No exact threshold found. |
| SababhehDyadicConvexReverse | DOI10.7153/mia-2017-20-03 §2 Thm1–2 pp32–34; convex real f, v≥0 or v≤−1, both finite dyadic midpoint-gap refinements of extrapolated value, even arbitrary endpoint order. | No exact dyadic refinement declaration found. |
| ZuoRenPowerConvexGap | DOI10.7153/jmi-2026-20-16 Thm2.2 pp252–253; nonnegative convex f on [0,1], 0<a≤b<1, natural power, both monotonicity cases cross-multiplied; covers zero-gap case, ratio only for positive denominator. | No exact power gap monotone pair located. |

## Axiom studies

| Module | Source and statement fidelity | Public prior-art screening |
| --- | --- | --- |
| AbstractClone | Fujii arXiv1904.06541, arity-sorted projections and substitution laws; rename composition/substitution and projection clone model. | Abstract vs concrete clone distinct, no exact Lean framework found. |
| AsymmetricNorm | Cobzaş asymmetric norm axioms (positive homogeneity, triangle, two-sided zero separation), symmetrization laws and max(x,0) model. | Quasimetric/ordinary seminorm related but no exact asymmetric vector norm structure found. |
| ChamberSystem | Barnhill–Thomas chamber equivalences indexed by panel type, typed nontrivial gallery append/reverse and residue transitivity, square model. | No exact Lean chamber framework found. |
| ConeNormQuadrant | Cone normed space explicitly specialized to positive quadrant of ℝ²; absolute scalar homogeneity, coordinatewise triangle, separation; max scalarization and concrete model. | Related Batch05 cone metric, but vector norm homogeneity is distinct; no precise prior located. |
| GeneralizedDeviationMeasure | Rockafellar D1–D4 arbitrary finite nonempty positive-atom space, strict positivity away from constants, translation, positive homogeneity, triangle; convexity and difference bound, concrete model. | No exact public Lean deviation measure found; broader than prior two-state draft. |
| InformationFlowClassification | Barwise–Seligman classification token/type satisfaction and infomorphism contravariant law (Goguen presentation §3.1); valid sequents transfer, composition and Bool model. | No exact Lean classification+infomorphism framework found. |
| KrepsMenuPreference | Kreps1979 complete transitive relation on nonempty finite menus, monotonicity, redundancy preserved under extension; redundant-union and persistent indifference, Bool model. | No precise Lean framework found. |
| ModalTransitionSystem | Larsen–Thomsen MTS must⊆may, refinement may-forward/must-backward and composition, optional/implementation witness. | Ordinary labelled transition systems distinct; no exact modal pair/refinement found. |
| Preclone | Ésik–Weil ranked operations, ordered slot substitution, rank additivity, units and associativity on valid lists; unary substitution, concrete model. | Ordinary clone distinct by use of disjoint argument slots; no exact match. |
| ScottInformationSystem | Scott five consistency/entailment rules on finite token sets, weakening and finite propagation, concrete Bool model; nonempty decidable token carrier, not claiming effective enumerable presentation. | No exact Lean finite consistency+entailment system found. |
| BishopTopology | Petrakis Def3.1.1 BS1–4, inhabited set of admitted real functions, constants/add/composition with bounded-interval uniform continuity/closure under uniform approximation, subtraction and model. | CS-topology and ordinary topology prior distinct from function-family Bishop axioms. |
| DempsterMassFunction | Shafer finite nonempty universe, nonnegative masses on subsets, empty mass0, total1; belief transform two-monotonicity derived and vacuous-mass model. | Ordinary probability/fuzzy-set topics distinct; no exact Lean mass/transform axiomatization. |
| FNormSpace | Mölder DOI10.1515/dema-2006-0417 p871 N1–N5, contraction under scalar abs(a)≤1, triangle, zero-separation, scalar continuity at zero; negation and reverse triangle, concrete absolute norm model. | Ordinary norm and prior b-metric not same F-norm framework. |
| FundamentalSymmetrySpace | Real algebraic fundamental symmetry, indefinite symmetric bilinear form, isometric linear involution J with positive definite induced h; symmetry/isometry/additivity, signature (1,−1) model. Explicitly not completed Krein space. | No precise Lean framework found. |
| FuzzyEntropy | De Luca–Termini axioms, normalized two-coordinate fuzzy memberships and sharpness order, zero iff crisp, maximum iff all halves, complement symmetry, monotonicity toward ambiguity, halfway bound and model. | No precise Lean entropy axioms found; explicit two-element specialization. |
| FuzzySimilarityMeasure | González-Caballero et al. Definition13, two-coordinate fuzzy subsets, [0,1] similarity reflexive/symmetric/nested-order monotonicity, stronger nested-interval bound, distance-derived model. | No precise public Lean similarity framework found; distinct from one-input entropy. |
| LabelledValuationAlgebra | Zaffalon et al. Def30 A1–A6 all present; finite variable labels, commutative associative combination, subset-only marginalization, label-preserving neutral valuations and union compatibility; elimination identity and non-idempotent additive model. | Prior domain-free information extraction algebra has different idempotent structure, no exact labelled valuation model. |
| RatzOrthogonalitySpace | Rätz O1–O4, explicitly real plane; zero orthogonality, determinant captures independence, scalar homogeneity, Thalesian relation, self iff zero and dot product model. | Ordinary inner product orthogonality/Birkhoff not Rätz abstract predicate. |
| SpanierQuasiTopology | Xu exposition slide8, compact Hausdorff probes in one universe; constants/pullback along continuous maps/finite jointly surjective gluing; product universal property and unrestricted-probe model. | Mathlib Condensed and CatDG concrete sites related, but no concrete condensed probe-quasitopology exact declaration located; CatDG general concrete sheaves remain long-term goal. |
| WeaklyDistanceRegularDigraph | Comellas et al. intersection parameters pᵢⱼᵏ based on directed distances x→z→y, distinct from standard Damerell normality; shortest-path step representation, no-shorter lemma and cycle model. | Undirected TauCeti prior excluded, directed weak framework no precise match. |

Initial exclusions: Sikorski differential space IsSikorski already formalized in LeftToSolve statements/mo-323044.lean, PR205578 https://lefttosolve.com/p/mo-323044; bornological vector space VectorBornology in mo-301748, PR315958 https://lefttosolve.com/p/mo-301748; distance-regular graphs SimpleGraph.IsDistanceRegular and many lemmas in TauCeti https://taucetiproject.org/roadmap.html?id=TauCetiRoadmap%2FDistanceRegularGraphsCodesAndPolygons ; finite decoherence functional already axiomatized in DeepMind FormalConjectures/OpenQuantumProblems/36 https://google-deepmind.github.io/formal-conjectures/src/FormalConjectures/OpenQuantumProblems/%C2%AB36%C2%BB/. Frölicher spaces in existing CatDG https://github.com/peabrainiac/lean-catdg and author confirmation https://peabrainiac.github.io/; excluded. Concrete minion family with minor closure in LeftToSolve arxiv-2503.13692 (mis-stated paper result, actual declaration still public); abstract minion conservatively excluded rather than claim independent abstract-vs-concrete result.

## Separate errata

Ren/Ighachane/Sababheh DOI10.7153/mia-2025-28-36, publisher p592 Thm5 Eq13 printed A+2(A−M)≤F but f=x² with identity Ψ, u=(0,2), equal weights yields 7/2≤1, false. Corrected A−2(A−M)≤F follows convex Jensen midpoint bound. Thm8 Eq20 p595 printed C−F≤2(C−2M), constant f=1 yields 0≤−2, false; correction removes inner factor2: C−F≤2(C−M). Independent primary-page inspection confirmed both errors. The separate verified companion `RenJensenMercerCorrections.lean` proves both counterexamples under the source assumptions and full finite weighted corrected convex inequalities in transformed coordinates φ=f∘Ψ⁻¹ (also Eq13 concave reversal). Root strict SHA256 6ab88c149f4feddb08ade09bfcc4f6077ce16a8f3d6393432cda93d98bd08ace independently matches the file; all five declarations use only standard axioms. `ERRATA_REN_JENSEN_MERCER.md` correctly scopes repair and identifies it as independent, not author-confirmed. Not counted in 60 main modules.


Crux MA239, Crux 50(3) March 2024 p108 Case 4: equation x²−x+1=3 printed alternatives −1 or3, but next paragraph actually tests 2. Verified correct exact iff −1 or2; 2 refutes printed classification and 3 gives7; other factor for x=2 is6, not 3^n for n≥0. Independent root `CruxMA239Typo.lean` three standard-axiom checks. Local intermediate typo only; no claim of auditing complete source classification. Not a main module.

Zuo–Ren DOI10.7153/jmi-2026-20-16 Thm2.1 p250 (p=1 increasing clause), Thm2.3 p253 (increasing log-convex clause): source permits signed real-valued g, or positive f with signed log f. Exact counterexample g(t)=t²−2/5, α=1/4,β=1/2,m=2 yields gap ratio117/16>3/2 and nonzero denominator −1/80. Positive increasing log-convex exp(g) has identical power-log gaps. Thm2.2 p252 already assumes nonnegative g but permits affine g(t)=1+t with identically zero gap; division domain must be specified. The main module ZuoRenPowerConvexGap treats the corrected nonnegative hypothesis, universally valid cross-multiplied inequalities, and ratios under positive denominator; this does not assert every p-generalization of the paper repaired. Independently inspected `ZuoRenSignedPowerGap.lean` (exact SHA256 2daa616aaa61813d83d4297d86fb255f11c737767afbeaf4ee041f49bfbfa279), six standard-axiom reports, and the scoped `ERRATA_ZUO_REN_SIGNED.md`. Separate erratum not counted; no author endorsement claimed.


Zuo–Ren same DOI Thm2.5(i) p253–254: primary formula lower bound α(1−α)/(β(1−β)) for nonnegative convex decreasing f, m≥1, 0<α<β≤1/2. The affine f(t)=1−t, m=1, α=1/4,β=1/2 satisfies all assumptions and positive denominator, but gives 1/2<3/4. Corrected α/β bound follows by convexity of f^m for nonnegative convex f with positive denominator; affine example at m=1 attains equality, so larger coefficient is not universal under source conditions. Independently checked exact source and current companion `ZuoRenDecreasingPowerRatio.lean` (three standard-axiom reports) and its scoped `ERRATA_ZUO_REN_DECREASING.md`; final independent root hash matches current source 18819f0c284a82cf8746e091490cb34cebf57dbf0e19e4188e300dbe3ef21491. Not counted in the 60 main modules.

## Final independent verification

The reviewed row set equals the 60 final `.lean` source filenames exactly (10 numbered/algebra contest, 10 geometry/other CIMC contest, 10 discrete journal problems, 10 analysis journal results, 20 axiomatic frameworks). For every one, independently recomputed SHA256 equals the root strict-run recorded digest and its dependency log contains no unexpected warning/error or custom axiom/`sorryAx`/native reduction. All 129 declaration reports are either axiom-free or depend only on `propext`, `Classical.choice`, `Quot.sound`. Breakdown: problems_number: 10 modules, 12 reports, problems_geometry: 10 modules, 23 reports, theorems_discrete: 10 modules, 19 reports, theorems_analysis: 10 modules, 12 reports, axiom_studies: 20 modules, 63 reports. Root staging reports 442 integrated main modules; separate errata companions not included. Batch08 adds five scoped errata index entries (the two Ren formulas; Crux MA239 intermediate typo; Zuo–Ren signed-value/ratio-domain clauses as one entry; Zuo–Ren Thm2.5(i)), represented by four new independently checked companion files. Project totals: 14 documented errata entries, 10 separate Lean companion files, all excluded from the 442 main module count.

All module-level source statements, explicit specializations and key consequences were lightweight reviewed against sources; no precise public Lean statement found within the documented bounded screen for retained entries. This is independent screening, not mathematical originality or a guarantee that undiscovered equivalent formalizations do not exist.

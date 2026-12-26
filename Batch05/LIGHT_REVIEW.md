# Batch 05 — independent light review (complete)

Review gate: 60 new modules, each a precise published statement or explicitly stated specialized framework with non-vacuity witness, checked against the pinned primary source. Whole-corpus screening considers the 202 baseline modules (commit 2169fc5), previous exclusions, Mathlib 4.19 and Archive, full canonical Lean Workbook + Plus (140,214), miniF2F/ProofNet/CompFiles, and targeted public searches including ATLAS/Trough wanted statements, LeanPool, Prove2Me, and domain-specific projects. Existing exact public Lean statements, even unproved, are excluded. Previously known weaker conclusions are explicitly disclosed if an independently new stronger exact target is accepted; no global-first claim.

Baseline local inventory verified: 202 prior module files; no duplicate basenames. Previous exclusion records remain preserved in Batch03 and Batch04 review documents. Final review checked 60 final source files against author's manifests and actual independent strict Lean compilation / printed axiom dependencies.

## Source and statement checks

### CEMC contest questions (10 selected)

| Module | Independent statement/source check | Prior-art screen |
|---|---|---|
| Euclid2011Q6b | Official 2011 Q6(b), square and quadratic; area 36 gives precisely a=1/2 or 32/9 in the two exhaustive boundary regimes; top roots symmetric. | No precise match; coordinate/trapezoid encoding explicitly documented. |
| Euclid2011Q10c | Official 2011 Q10(c), existence only; positive integer side distances and strictly positive area certified for (144,135,31), exact polynomial. | No precise match. |
| Euclid2017Q8b | Official 2017 Q8(b), perpendicular side-2 squares and right-isosceles parallel top triangle, solid volume via documented prism/pyramid decomposition. | No precise match; algebraic volume encoding. |
| Euclid2018Q5b | Official 2018 Q5(b), radius 18 and one-sixth circle, equal-area cut AP; OP=2√3π, within segment. | No precise match; unrelated CompFiles geometry false hit. |
| Euclid2018Q6b | Official 2018 Q6(b), exact piecewise trajectories for 297 m and speeds 6,5,7.5, time range [0,99]; both meetings. | No precise match. |
| Euclid2018Q7b | Official 2018 Q7(b), square diagonal slope 2, both adjacent slope denominators nonzero and sum −8/3. | No precise match. |
| Euclid2019Q10a | Official 2019 Q10(a), independent uniforms on ordered distinct labels, precise disjoint win events and cardinality ratio 7/15. | No precise match; finite probability model and prose game reduction. |
| Euclid2021Q5b | Official 2021 Q5(b), rectangle/equilateral triangle/diagonal parallel side, correct width and ratio √(7/4). | No precise match. |
| Euclid2024Q7a | Official 2024 Q7(a), diametrically opposite runners, positive speeds and exact encounter equations, L=350. | No precise match. |
| Euclid2025Q8a | Official 2025 Q8(a), independent test pass probabilities and correct complement 7/10; also certifies each probability. | No precise match. |

Selected replacement in number/algebra group: Euclid2025Q9c, official 2025 Q9(c); two distinct positive four-term APs step 2n for every n>3, cubic has three explicitly distinct rational roots. No precise matching Lean declaration found in available screening. Counted in number/algebra, not geometry.

### Number/algebra contest questions (10 selected)

| Module | Source match and precise scope | Prior-art screen |
|---|---|---|
| BMO2022R1Q1 | Official BMO R1 November 2022, Q1; exact three-digit house count divisibility condition, complete classification. | No exact match. |
| BMO2023R1Q2 | Official BMO R1 November 2023, Q2; exact two recurrence branches and consecutive pair implication. | No exact match. |
| BMO2023R1Q4 | Official BMO R1 November 2023, Q4; positive n and n·2^n+1 square iff n=2 or3. | No exact match; unrelated recurrence in Workbook55933. |
| BMO2024R1Q5 | Official BMO R1 November 2024, Q5; least >1 sixth-root residue for prime p, next or second-next also root. | No exact match. |
| BMO2025R1Q2 | Official BMO R1 November 2025, Q2; all real solutions to exact three equations, four triples. | No exact match. |
| BMO2025R2Q1 | Official BMO R2 January 2025, Q1; every positive reciprocal is finite sum of distinct positive triangular number reciprocals. | Workbook5252/30079/Plus23074 related first-n sum (not the quantified existence statement). |
| Austrian2021PreliminaryP1 | Official 2021 ZWF P1: a+b+c=1, positive a,b,c, sum with denominators 2a+1,3b+1,6c+1 ≤1/2 and equality iff 1/2,1/3,1/6. | No precise match; related different four-variable inequality Workbook47232/Plus15214. |
| Austrian2022FinalP1 | Official 2022 BWF P1; positive-integer-domain function encoded on ℤ with positive-preservation and positive restrictions; exact divisibility ↔ identity there. | No exact match. |
| Austrian2021FinalP1 | Official 2021 BWF P1; distinct natural numbers including 0, cube inequality and iff equality exactly consecutive naturals. | No exact match; known cubic identity is merely helper. |
| Euclid2025Q9c | Official 2025 Q9(c), two distinct positive 4-term APs step 2n for all n>3, three pairwise distinct rational roots. | No exact match; replacement, see source check above. |

**Exclude** Austrian2022PreliminaryP1: full double inequality exactly in canonical `lean_workbook_plus_77883`, upper bound already in `lean_workbook_17675`, `43941`, `48046`. Austrian2023FinalP1 has strictly stronger parameter α≠0 classification but special α=−1 instance already exists in `lean_workbook_4564`, `6574`, `30406`, `41369`; conservatively replaced by Austrian2021FinalP1 / Euclid2025Q9c (two replacements total).

### Journal mathematical problem claims (10 selected)

| Module | Claim checked | Prior-art screen |
|---|---|---|
| CruxMA256 | Positive decimal integer times 4 rotates last digit to front; minima across all digit lengths and explicit 102564 witness. | Known OEIS A092697/A146569, no exact Lean matching statement in available scans. |
| CruxMA260 | Factorial product through (4n)! equals positive M²(2n)!; n=3 specialization N=6. | No exact matching statement. |
| CruxMA282 | Exact divisible expression 18∣2^(2n+5)+9n²+3n+4, all natural n. | No exact matching statement. |
| CruxMA306 | Arbitrary finite base-7 coefficients ≤6; sum award value 777777 yields total 21 and witness. | No exact matching statement; generic digit uniqueness not the specific claim. |
| CruxMA323 | Exact ten unordered symmetric alliances of five people, minimum number of equal-degree pairs. | No exact matching statement. |
| CruxMA324 | Full distinct nonzero three-digit mediocre permutation-average classification/max 629. Also 2015 CMO Qualifying Repêchage primary source. | No exact matching statement in Workbook+Plus; original CMO provenance verified. |
| CruxMA357 | 41 distinct rooks on 10×10 board force five pairwise nonattacking; includes stronger finite matching bound. | No exact matching statement; generic matching tools not same claim. |
| CruxMA361 | Cyclic moves on 1001 boxes encoded by inductive move count; divisibility invariant. | No exact matching statement. |
| CruxMA388 | Sign-pair replacement rule formalized by state relation; parity invariant yields final sign for 1000+,999−. | Prior batch backup, not previously published; no exact public Lean match. |
| CruxMA395 | Positive counts from original box/ball constraints yield unique (309,367,324). | No exact matching statement. |

Exclusions: CruxMA366 conservatively discarded: `ATLAS/WantedExt/NumberTheory/Digits/PermutipleWanted.lean` contains same 87912 digit-reversal example/close declaration (even without uniqueness). Other unselected candidates not counted.

Reserve only (not part of selected 60): Euclid2025Q8b: 2025 official source Q8(b); four-digit palindrome digit characterization and exact pair membership encode 1001≤n<m≤9999 and 35∣m−n; cardinality 91, no exact public match from current screening.

### Published analysis claims (10 selected)

| Module | Source and claim scope | Prior-art screen |
|---|---|---|
| AliyevTriangleQuintic | Aliyev 2024 DOI 10.1186/s13660-024-03107-3 p.3 parametric triangle inequality and corresponding sum-of-squares gap; all real parameters and strict triangle sides. | No exact match in formula/corpus search. Distinct from excluded λ3=25 result. |
| ChesneauPowerUnconditional31 | Chesneau 2026 DOI 10.28924/ada/ma.6.21 Theorem 3.1: full two-parameter cyclic rational inequality and gap identity. | No exact matching statement; not earlier different Chesneau paper. |
| ChesneauPowerUnconditional37 | Same Chesneau publication Thm3.7: cyclic rational squared-denominator parameter inequality and gap identity. | No exact matching statement. |
| ChesneauPowerConditional41 | Same publication Thm4.1: both directions by sign of pq, including zero boundary; exact gap. | No exact matching statement. |
| ChesneauPowerConditional42 | Same publication Thm4.2: both directions by sign of p(p+q), including zero boundary; exact gap. | No exact matching statement. |
| MarghidanuLacunaryConvex | 2025 Nesbitt lacunary sums Prop12 Eq14; convex increasing and explicit membership in interval, correct universal f formulation. | No exact matching statement; different from older fixed power instances. |
| MarghidanuLacunaryVariablePowers | Same paper Eq11 with strict triangle conditions, each exponent variable and conclusion >2. | No exact matching statement. |
| MilevQuarticSufficient | Milev & Milev JMI 2016 Lemma1.1/Eq3, exact cyclic w1..w4 and all-real nonnegativity sufficient coefficient threshold; explicit SOS identity. | No exact match; cited older classical mathematical criterion not itself a formal matching statement. |
| MilevMilevQuarticCone | Same paper Theorem2: full universal nonnegative xyz iff a,b,d≥0 and c+2√(ab)≥0. | No exact matching statement. |
| ZhangXiGeometricMeanPowerCriterion | Zhang–Xi 2026 Theorem3.8 Eq3.2 valid ≥ direction; p<q, equivalent p+q≤0 (p≤0 automatic). Published opposite direction as stated contains false extra p≥0 restriction; corrected reverse criterion p+q≥0 is separately proved with formal counterexample p=-1,q=2. | No exact matching statement in the available search. |

Excluded analysis candidates: Aliyev λ3=25 exact Workbook existing; Marghidanu Prop3 reverse statement Workbook Plus51199; Meštrović printed Eq2 chain false for e.g. a=.01,b=1, so discarded instead of silently weakening. Marghidanu fixed-exponent prior variants are not counted. Chesneau source-stated sufficient equality cases checked in final revisions (all variables equal and zero parameters/products); Marghidanu convex all-equal witness checked; Zhang–Xi full corrected reverse iff and formal counterexample to printed extra condition (-1,2) provided.

### Specialized axiomatic systems (20 selected)

| Module | Source scope and meaningful consequence/model | Prior-art screening |
|---|---|---|
| BMetricSpace | Czerwik b-metric s≥1, three-edge weighted bound, finite nonmetric witness. | Mathlib mentions related quasi/semi-metric structures as future work for p<1; no exact public framework found. |
| BipolarMetric | Mutlu–Gürdal bipolar B0–B3, two nonempty subsets and cross rectangle triangle; central overlap restriction. | No exact framework match. |
| BrouwerZadehLattice | Mureşan source BZ framework bounded lattice, antitone involution, pseudo-Kleene and Brouwer complement; derived triple complement/idempotence and finite witness. | No exact framework match. |
| ChoquetGrill | Grills as nonempty upward union-prime families excluding ∅; sector dual intersection-filter law derived; model. | No exact framework match. |
| CoarseProximity | Bornology and coarse proximity union/symmetry/unbounded/strong axioms; bounded perturbation invariant and Nat model. | No exact framework match; coarse spaces not equivalent declarations. |
| ConeMetricQuadrant | Huang–Zhang JMAA 2007 Definition1 and Example1 explicitly positive ℝ² quadrant, fixed-cone scoped axioms; sum scalarizes to metric and explicit model. | Searches also K-metric/vector-valued metric; UniformCone ordinary metric unrelated, no exact match. |
| DawidSeparoid | Join-semilattice P1–P5 conditional independence and contraction equivalence; concrete model. | No exact matching formal framework found. |
| DhageDMetric | Full nonnegativity/separation/permutation/tetrahedron generalized D-metric axioms; finite explicit counterexample to diagonal ordinary triangle, avoids disputed topological claims. | Alias generalized D-metric searched; no exact prior. |
| BFAlgebra | Walendziak 2007 *On BF-algebras*, B1/B2/BF; derived involution and symmetric zero relation; Fin3 model fails the exact BG identity, distinguishes from prior B-algebra. | No exact public Lean match; GE preprint has no BF-algebra occurrence. |
| GeneralizedBooleanQuasiring | Chajda–Länger GBR identities (1)–(8), involution/absorption derived without assuming associative addition. | No exact public framework found. |
| HyperBCKAlgebra | Kondo HK1–HK4 with nonempty relational hyperoperations, lifted exchange and nonempty hyperproducts/model. | No exact public framework found. |
| MerotopicNear | Merotopy near-family M1–M4, binary nearness union condition and common-point model. | No exact public framework found. |
| PseudoBCKAlgebra | Jun 2002 Definition2.1 exact a1–a6; antitonicity/transitivity/right-zero as p1,p2,p6; model. | No exact public framework found. |
| PseudoEffectAlgebra | Published pseudo-effect (i)–(iv), partial Option operation models partial associativity, unique opposite complements, zero neutral and model. | No exact public framework found. |
| BagSamantaFuzzyNorm | BS N1–N5 (2014 source describes omission of left continuity; N6/N7 optional); reflection, balanced estimates, explicit step fuzzy norm. | No exact framework match. |
| GahlerTwoNorm | Primary source AZJM 2025 p.2 defines Gähler 2-norm, dimension≥2; shear invariance and determinant area model. | No exact match; conventional ℓ² norm or determinant identities not same two-vector axioms. |
| JleliSametMetric | Jleli–Samet 2015 Def2.1 D1–D3; extended distance, positive finite constant and tail limsup; uniqueness of limit. | No exact matching framework found. |
| LiuCredibilityMeasure | Li–Liu normality, monotonicity, self-duality, arbitrary indexed maximality below 0.5, exact source Appendix A; zero-union/full-intersection consequence. | No exact matching framework found. |
| LiuUncertainMeasure | Liu's exact single-space normality/duality/countable subadditivity on full event algebra, derive monotonicity; product-space axiom appropriately outside scope. | No exact matching framework found; distinct from credibility measure. |
| MengerMinMetric | Menger probabilistic metric distribution axioms with continuous minimum t-norm (explicit standard t-norm in primary paper, Def2.1–2.3); unique limit and model. | No exact matching framework found; specialization stated, not broad claim. |

Other candidate framework exclusions: GE-algebra is already publicly Lean-checked in [preprint 202610.1830](https://www.preprints.org/manuscript/202610.1830); canonical hypergroup already exists as `AddCanonicalHypergroup` in `PaperLib.Algebra.Hyperstructure.Basic` (see [KrasnerHyperring.lean](https://github.com/google-deepmind/formal-papers/blob/v4.36.0/PaperLib/Algebra/Hyperstructure/KrasnerHyperring.lean)). Both replaced by BF-algebra. Pith public full/closely overlapping declarations on Zinbiel (2411.09532,2412.20599), Novikov (2607.00323,1204.6373), Nijenhuis (2112.00332), Rota–Baxter (2011.14390), dendriform/Reynolds/averaging (2411.15358), Lie–Yamaguti (1805.04998), truss/averaging/Reynolds/Nijenhuis (2504.19293), GitHub JordanAlgebra `Jordan/JordanTriple.lean`; Bol loop conservatively excluded. These are exclusions, not counted. Specialized systems are axiomatic interfaces plus derived consequences and realizations, not proofs of axioms in an unconditional theory.

## Final light review gate

- Exactly **60 selected module files** compared against **60 unique review rows**, with no missing or extraneous rows. Counts: CEMC 10, number/algebra 10, journal problem claims 10, research analysis 10, specialized axiomatic systems 20. Sources and mathematical scope reviewed, including documented coordinate/finite-probability reductions and corrected source claims where needed.
- Final strict independent compilation logs and SHA-256 records (collected in [VERIFICATION.txt](VERIFICATION.txt)) checked against all 60 actual staged source files. All hashes match, all 60 have dependency records, and no errors, warnings, `sorryAx`, `ofReduceBool`, or unexpected axiom dependencies were found.
- **144 printed dependency records** across 60 files (19 geometry, 10 number/algebra, 23 journal math, 29 analysis, 63 axiom studies), either no axioms or only standard `propext`, `Classical.choice`, `Quot.sound`. The complete repository build of all 262 modules subsequently completed successfully.
- Rejected and reserve files are not counted. This is bounded public prior-art review, not a proof that no other public or private formalization could exist, and not a claim of mathematical originality.

# Batch 06 — independent light review (complete)

Baseline initial public main: `5b6d3b7` (then `e7e84d5` for licensing/errata only), 262 published modules (2 historical exclusions retained separately in project records). Candidate screening checks source/provenance and statement/domain precision, actual prior public Lean declarations (including unproved/wanted statements), existing baseline and exclusions, Mathlib/Archive, canonical Lean Workbook + Plus (140214 records), miniF2F, ProofNet, CompFiles, targeted public ATLAS/Trough, Google DeepMind Formal Papers/Pith and other accessible public Lean repositories. A matching other proof assistant does not mean already formalized in Lean; such overlap is disclosed when found. Review is bounded, not a guarantee of global novelty.

## Candidate exclusions and overlap so far (not counted)

- BMO2019 R1 Q6: exact natural-language functional equation already in canonical `lean_workbook_plus_5663` (raw entry 62984; formal statement malformed/incomplete but same source target), conservatively rejected and replacement requested.
- BMO2019 R1 Q1 second half already in Mizar `NUMBER12:44` ([source](https://mizar.uwb.edu.pl/version/current/html/number12.html)); no precise Lean translation found in current search. Candidate can only be counted as a Lean formalization, not first proof-assistant formalization.
- Prior-batch source corrections remain independent notices: Zhang–Xi 2026 Thm3.8 valid corrected reverse iff and quantified counterexample in Batch05; Xu–Sun–Chen 2026 Lemma4 endpoint typo with exact corrected proof in Batch04. New Chesneau DOI10.15849/ijopcm.v19i4.99 uniform-weight equality issue at Thm4.1/Cor4.2 confirmed from primary source, pending independent correction module. The errata catalog is separate from the 60-module production count, identifies source/error/counterexample/correction/proof and does not claim author acknowledgment. Meštrović chain previously discarded; now separate formal counterexample and valid narrower replacement bound, see correction catalog below.

- RadulescuOddPowerLinearCycle (Thm3.4) excluded conservatively: true n=1 specialization of broad erroneous unproved Workbook6789; replaced by Thm2.2 signed real powers diagonal.
- PlayableEffectivity excluded: existing [ITP2024 coalition logic Lean formalization](https://drops.dagstuhl.de/storage/00lipics/lipics-vol309-itp2024/LIPIcs.ITP.2024.28/LIPIcs.ITP.2024.28.pdf). InterlacedBilattice excluded: existing [Linglib.Interlaced](https://linglib.io/docs/Linglib/Logic/Bilattice/Interlaced.html). Replaced with ChajdaBasicAlgebra and PseudoBLAlgebra.

## Final selected module review


### Contest questions: geometry/modeling (10)

| Module | Independent source / statement scope | Public-prior screen |
|---|---|---|
| CSMC2022A4 | Official 2022 A4: AC=625, AD=600, two right triangles, BAC twice DAC; BC=336 via precise trigonometric encoding. | No exact match in current corpus/targeted search. |
| CSMC2022A5 | Official 2022 A5: circle diameter 2√19, line chord and perpendicular feet, CP=DQ=1 and BQ=2AP, exact coordinate encoding AP=√15/2. | No exact match. Replaces duplicated 2024 B2(c). |
| CSMC2023B1d | Official 2023 B1(d): trapezoid parallel section, equality of two trapezoid areas; PQ=13. | No exact match. |
| CSMC2023B2b | Official 2023 B2(b): lattice points in half-integer rectangle, slope 5/3 integer intercept, at least15; exact point-index bijection and greatest b=24. | No exact match. |
| CSMC2023B2c | Official 2023 B2(c): no lattice point for every slope in open interval (2/7,n); maximal endpoint 27/94 with direct boundary counterwitness. | No exact match. |
| CSMC2024A5 | Official 2024 A5: equal-angle hexagon with sides6,2; normalized coordinate diagonal intersections and shoelace area 30√3/7, minimum denominator and numerator (2700,7). | No exact match. |
| CSMC2025A5 | Official 2025 A5: two cones from circular sectors, valid heights and exact angle 360√(5/21) using volume equations. | No exact match. |
| CSMC2025B2b | Official 2025 B2(b): PT/PR angle relation within triangle, TR=25, dot/cross identity as documented. | No exact match. |
| CSMC2025B2c | Official 2025 B2(c): triangle X=(0,0),Y=(7,24),Z=(15,0), angle ratio and segment ray conditions yield W=(81/8,117/8). | No exact match. |
| Euclid2025Q8b | Official Euclid 2025 Q8(b): four-digit palindromes 1001..9999, m>n, 35 divides m−n; exact digit point and filtered-pair equivalence, cardinality91. | Previously checked reserve only, no matching Lean found; not published before this batch. |

### Contest questions: number/algebra (10)

| Module | Independent source / statement scope | Public-prior screen |
|---|---|---|
| BMO2018R1Q3 | Official BMO1 Nov2018 Q3: two integer products with differences9 and6, common value iff −8,0,112. | No exact match. |
| BMO2019R1Q1 | Official BMO1 Nov2019 Q1: existence of three <200 prime quintuplets and unique sextuplet start q=5. | Mizar NUMBER12:44 previously proved second half, no matching Lean found. |
| BMO2019R1Q2 | Official BMO1 Nov2019 Q2: integer recurrence with quadratic constraint for every index, classification iff starting integer odd. | No exact match. |
| BMO2020R1Q1 | Official BMO1 Nov2020 Q1: Alice initial integer −100..100, Bob doubles, Alice subtracts45; eventually repeated value iff 0,30,42,45. | No exact match. |
| BMO2021R1Q1 | Official BMO1 Dec2021 Q1: exhibit three even numbers <400 having six distinct sums of consecutive positive odd numbers; witnesses240,288,336. | No exact match. |
| BMO2025R1Q1 | Official BMO1 Nov2025 Q1: sum of positive distinct divisible triple (“ramp”) iff prime power≥7 and not8. | No exact match; replaces prior Workbook Q6 target. |
| CSMC2022B2b | Official 2022 B2(b): for positive integer m, nearest perfect square to (m+1/2)²+(m+1/2) at difference1/4; verifies all integer squares. | No exact match. |
| CSMC2023A5 | Official 2023 A5: integer r,p exact quadratic relation, all six pairs. | No exact match. |
| CSMC2024B2b | Official 2024 B2(b): transformed quadratic with two distinct positive roots from existing distinct positive roots; exact coefficient relation and square-root witness. | No exact match. |
| CSMC2024B2c | Official 2024 B2(c): original cubic recursion through f100; proves three distinct positive real roots. | No exact match; duplicate geometry version removed. |

### Journal mathematical problem claims (10)

| Module | Independent statement/scope check | Prior-art screen |
|---|---|---|
| CruxMA261 | Crux MA261/2016 Hamilton H5: five distinct positive integers ≤8 with mean equal median; 10 choices, exact membership. | No exact match. |
| CruxMA264 | Crux MA264/2019 Hamilton P4: difference of two four-digit palindromes equals three-digit palindrome, unique difference121 and witness. | No exact match. |
| CruxMA265 | Crux MA265/2016 Hamilton H6, also 2017 Australian MC junior P30: product of consecutive positives with specified digit pattern yields 474474, proves uniqueness and witness. | No exact match; exact 474474 and source IDs searched. |
| CruxMA286 | Crux MA286: cyclic mixed odd fifth and third powers equal iff all three real variables equal. | No exact match. |
| CruxMA287 | Crux MA287/2022 Australian MC senior P30: five-person race, every position changes, exactly two runners improve, count21. | No exact match; unrelated generic derangement recurrence Workbook32164/Plus62105. |
| CruxMA288 | Crux MA288/2021 Australian MC senior P28: 20×21 grid with green/gold rule and boundary, full uniqueness and count99. | No exact match. |
| CruxMA301 | Crux MA301/2016 LSU team P7: uniform residue-class marble choices, exact counting/probability 1/n. | No exact match. |
| CruxMA302 | Crux MA302: 5³ painted-cube finite position and orientation outcomes, favorable count342 and probability57/125. | No exact match. |
| CruxMA304 | Crux MA304/2016 LSU team P10: three increasing group sizes, total80 internal handshakes; unique (5,6,11), total22. | No exact match. |
| CruxMA310 | Crux MA310: triangle-free finite simple graph, exactly two common neighbors for every nonadjacent pair forces regularity; alternate textbook provenance Douglas West and JHU Graph Theory HW3. | No exact matching statement in corpus or public Lean searches; generic strongly regular graph infrastructure not equivalent. |

### Research analysis claims (10 selected)

| Module | Independent source/claim scope | Public-prior screen |
|---|---|---|
| RadulescuOddConvexCyclic | Radulescu et al. MIA 2012 Lemma2.1, exact odd increasing superadditive-on-positive f and all real cyclic variables, inequality. | No precise matching declaration. |
| RadulescuOddExponentClassification | Same paper Thm3.3, positive odd n, universal positivity iff n∈{1,3,5}, necessary counterexample (−1,5,−2); includes positive cases. | Related false broad odd m,n claims Workbook6789 and Plus71112; fixed cubic case exists in 11 merged corpus records, not separately counted. Exact iff classification not present. |
| RadulescuSignedPowerDiagonal | Same paper Thm2.2, every real α≥1 and all real x,y,z, signed-power cyclic diagonal sum nonnegative; exact source function sα. | Full Workbook+Plus signed real power/absolute-value cyclic formula search 7 unrelated hits, no precise matching declaration. |
| RadulescuOrderedQuartic | Same paper Lemma2.4, exact ordered x≥y≥1 and polynomial lower bound. | No precise match. |
| RadulescuSignedPowerNecessity | Same paper Thm2.3, positive real signed-power parameters and universal positivity imply upper bound infimum of explicit log ratio over t>3. | No precise match. |
| RadulescuUpperExponentBound | Same paper Thm3.5, necessary n≤ψ(m) and ψ(r)≤4.74r for r≥3. ψ real-valued, printed ℕ codomain inconsistent with formula; exact formula and bounds verified. | No precise match; related broad cycle family separately disclosed. |
| RenPartitionTriangleRefinement | Ren–Ighachane–Sababheh 2026 DOI10.1186/s13660-026-03494-9 Thm2.1: partitioned norm-bound refinement on each m-bin, arbitrary normed-space x,y. | No precise matching statement. |
| RenPartitionTriangleReverse | Same paper Thm2.2, main partitioned reverse triangle bound. | No precise matching statement. |
| ChesneauThreeWeightNesbitt | Chesneau 2026 DOI10.15849/ijopcm.v19i4.99 Thm2.1 explicitly restates Wu–Furdui 2011 Thm7 DOI10.11650/twjm/1500406215; exact α,β,γ≥0, sum positive and 2α≤β+γ condition. | Original mathematical source and formula screened; no matching Lean statement found. |
| ChesneauMultipleVariableSum | Chesneau 2026, Some Contributions to Multiple-Variable Cyclic Inequalities Thm1; finite sum for positive x,r, λ≥0, 1≤p<2+λ and ∑r≤∑x. | No precise matching statement, source equality iff p=1 or λ=0 or all r_i=x_i verified in final module. |

### Specialized axiom systems (20 selected)

| Module | Independent source and scope | Prior-art screen |
|---|---|---|
| AlmostDistributiveLattice | Swamy–Rao 1981 exact (noncommutative) lattice identity system; derives idempotence/absorption; proper model. | Prior Mizar LATTAD_1, no matching Lean translation found. |
| BGAlgebra | Kim–Kim 2008 B1/B2/BG, cancellation and zero relation; model fails B axiom distinguishing previous B/BF studies. | Public named framework search no exact Lean. |
| BiCapacity | Grabisch–Labreuche bi-capacities on disjoint positive/negative event pairs, opposite monotonicity and normalization; sandwich/bounds derived. | No precise Lean match; previous 2-monotone capacity different single-event type. |
| GahlerTwoInnerProduct | Diminnie–Gähler–White real 2-inner product, independent vector pair, ternary form and exchange/symmetry/additivity/homogeneity; derives second additivity and determinant-type model. | No precise Lean match; stronger distinct ternary form from prior two-norm. |
| InclineAlgebra | Cao–Kim–Roush idempotent semigroup addition, product distributed and contracting; induced order monotonicity. | No precise named Lean match. |
| ChajdaBasicAlgebra | Chajda–Kühr primary Definition2 BA1–BA4, comparison law and finite noncommutative orthomodular model distinguishes from MV. | No precise matching Lean class; sectional-involution alias and Pith screened. |
| LatinBitrade | Cavenagh–Drápal–Hämäläinen disjoint partial Latin pair with three equal projections, nonempty, no singly occupied row. | No precise named Lean match. |
| LumerSemiInnerProduct | Real Lumer–Giles semi-inner product linear first, homogeneous second, positive definite, squared Schwarz; derives squared triangle. | No precise matching Lean class. |
| NearPolygon | De Bruyn near polygon partial linear space with graph-distance step and unique nearest line point; distance exactly one larger for another line point, 2×2 grid; explicit nonempty P/L added. | No precise Lean matching class. |
| NearSemiring | Chajda–Länger right near-semiring, one-sided distributivity with nonassociative multiply allowed; induced additive order and left-distribution-failing model. | No precise Lean matching class. |
| OrthoimplicationAlgebra | Abbott orthoimplication source, unit and three operation laws; right/left unit, antisymmetry; explicit finite model fails Abbott exchange. | No precise public Lean named class; distinction from prior Abbott implication algebra verified. |
| PartialGeometry | Bose pg(s,t,α) finite incidence cardinalities and unique lines, α=1 forces triangles collinear; explicit nonempty P/L added. | No precise Lean matching class. |
| PseudoBLAlgebra | EMIS source Section1 bounded lattice monoid, two residuals, paired divisibility/prelinearity; order test and Heyting chain witness violating pseudo-MV double negation. | No precise matching Lean class; alternate DR-l-monoid and prelinear/divisible/residuated search. |
| QuantumBAlgebra | Source-specific two implications on a poset, four exact axioms, derives unique unit when it exists and antitonicity. | No precise public Lean match. |
| QuantumGradeTwoMeasure | Sorkin quantum measure on full event algebra, grade-two sum rule for pairwise disjoint events; derives four-event identity. | No precise Lean matching class from current named searches. |
| QuasiImplicationAlgebra | Hardegree Sasaki quasi-implication system QS1–3; repeated antecedent and mixed square; six-element Sasaki model fails quasi-commutativity of OIA and Abbott IA. | Existing non-Lean presentation (Metamath-related proceedings), no matching Lean declaration; distinction from earlier Abbott system. |
| SectionalPseudocomplementedPoset | Chajda et al. defining cone condition plus greatest candidate, poset with top; implication order characterization. | No precise public Lean class found. |
| SemiDeMorganAlgebra | Sankappanavar five negation equations in bounded distributive lattice, double-negation image and non-involutive model. | No precise matching Lean framework. |
| SugenoLambdaMeasure | Normalized finite-event λ-measure disjoint union formula, factorization and nonadditive witness. | No precise Lean match; unrelated Sugeno fuzzy integral used in external Python scoring not Lean. |
| TakahashiConvexMetric | Source metric convex interpolation inequality over t∈[0,1], exact endpoint distances derived for arbitrary operation satisfying it. | No precise matching Lean framework; generic convexity infrastructure not same metric axiom class. |

## Other independently verified source issues (separate errata)

- Crux MA263, published solution p395 (50(8), 2024), displays `PQ=c−(c−a)−(c−b)=a+b−2c`, whose last term is algebraically wrong; `PQ=a+b−c`. The subsequent proof uses the corrected expression and its final identity is valid. Concrete triangle (3,4,5): erroneous expression −3 versus actual positive length2. Corrected identity and counterexample available in separate Lean companion; no extra module count.
- Crux MA288, French text p391 of same issue, simultaneously specifies gold leftmost column and green leftmost top-row cell. English p389 specifies second-leftmost top-row cell green; no contradiction. Corrected English-source recurrence formalized with main problem and explicit French conflict proof. This is a translation/printing issue, not a failure of the English mathematical problem.
- IP provenance check: source comments and manifest mathematical restatements sampled across groups are formula/definition summaries with citation links, not lengthy copied prose; no third-party Lean code intentionally imported except standard pinned Mathlib dependencies. Errata use minimal necessary source wording and mathematical equations; no original article PDFs republished. This is a lightweight provenance review, not a legal guarantee.
- Meštrović 2024 Eq.(2) p27 and Eq.(4) p28 explicitly assert √((Q²+H²)/2)≤(Q+G)/2. Source counterexample (a,b)=(1,100) implies LHS>50 and RHS<40.5; strict reversal independently Lean checked. Valid replacement upper bound A proved with gap ab(a−b)²/[2(a+b)²] and equality iff a=b. Not a claim that the entire original chain has been re-proved, nor is this counted among new main modules.

## Final mechanical evidence

The 60 selected source files match the 60 table rows exactly. All 60 current SHA-256 digests match the independently rerun root strict-validation records. The logs contain 155 explicit declaration-level axiom dependency records (axiom_studies: 83, problems_geometry: 17, problems_number: 10, theorems_analysis: 17, theorems_discrete: 28); all reported dependencies are absent or limited to `propext`, `Classical.choice`, and `Quot.sound`. No error/warning, `sorryAx`, or `Lean.ofReduceBool` appeared in those selected-module logs. Supplemental errata are counted separately; whole-repository integration of 322 main modules completed successfully; see VERIFICATION.txt.

# Batch 09 — independent lightweight review (complete)

Baseline public main a73c6d6451d343eb6b4be6bb3eac1392b04b8989: 442 main modules, 14 scoped errata entries and 10 independent companions. Screen against existing modules/exclusions, pinned Mathlib, canonical Workbook/Plus 140214, miniF2F, ProofNet, CompFiles and targeted public Lean declarations, including unproved/wanted/sorry. Bounded search, not proof of mathematical novelty or an undetected global first. Independently verify actual source scope and root strict log/hash.

## Number/algebra contest (10)

| Module | Source and statement fidelity | Public prior-art screening |
| --- | --- | --- |
| BMO1999R1Q1 | UKMT Jan1999 Q1; distinct four integer ages2–16 and two shifted square constraints; exact two ordered possibilities (3,6,15,16),(3,7,10,12). | No precise match. |
| BMO1999R1Q3 | UKMT Jan1999 Q3; find positive c for xy²−y²−x+y=c with exactly3 positive integer pairs; c10 gives iff list (1,11),(2,3),(4,2). | No precise match. |
| BMO2000R1Q4 | UKMT Jan2000 Q4; initial1 and a_n=kn+(−1)^n a_(n−1), k>1; proved recurrence from closed form and exact k values3,23,87,667,2001 reaching2000. | No precise match. |
| BMO2001DecR1Q1 | UKMT Dec2001 Q1; positive m,n odd n, 1/m+4/n=1/12; exact 3 pairs. | No precise match. |
| BMO2001JanR1Q1 | UKMT Jan2001 Q1; digit-sum of 10^n−n divisible170, two-digit n; exact 20,39,58,77,96. | Ordinary MSE and math-training text but no precise Lean match. |
| BMO2001JanR1Q4 | UKMT Jan2001 Q4; integer nearest sqrt n with halves up, 2001 consecutive terms of a_n=n+nearest sqrt; minimal start1001001. | No precise match. |
| BMO2003R1Q4 | UKMT Dec2003 Q4; reserve previously screened and not counted, no three consecutive elements in subsets of1..10 incl empty; membership iff + count504. | No precise match; related ordinary tribonacci count not located in Lean. |
| CSMC2020A5 | Official CEMC 2020 A5; 3sin x+4cos y=5 and 4sin y+3cos x=2 entail sin(x+y)=1/6. | No precise match. |
| CSMC2019B2c | Official CEMC 2019 B2(c), positive GP four terms with a≠b, reciprocals of first, second, fourth in AP; exact ratio golden ratio with existence. | No precise match. |
| CSMC2021B3 | Official CEMC 2021 B3 all three parts, sine/cosine-type additive identities and f not identically zero, f0=0,g0=1,h5h(−5)=1, bounded hypothesis gives h2021=1. | No precise source declaration found. |

Exclusions: BMO2000R1Q2 exact Workbook13543; BMO2001DecR1Q5 Workbook31582 strict monotone functional equation same as source, extra positive-range condition follows since f=0 contradicts source m=0; BMO2001DecR1Q3 exact/partial source Workbook/Plus indices51205,60130,63622,66047. CSMC2020A6 excluded conservatively due same selfsimilar hypotheses at differing targets (Workbook19858,24989, Plus27512,69840,78631). Reserve BMO2003R1Q4 previously screened in Batch08, source UKMT bmo1-2004.pdf Q4 (empty set allowed, no three consecutive) and count504, no precise Lean prior; selected in this batch only; current selected file verified.

## Geometry and other contest (10)

| Module | Source and statement fidelity | Public prior-art screening |
| --- | --- | --- |
| CIMC2021A6 | Official CEMC 2021 A6, 6 disjoint pairs of socks, four random draws without replacement, exactly one intact pair; 240/495=16/33. | No precise matching count. |
| Fermat2023Q18 | Official CEMC 2023 Q18 robotic jump cycle east1 north2 west3 south4; displacement (−162,−158) iff323 jumps, digit-square sum22. | No precise match. |
| Fermat2023Q21 | Official CEMC 2023 Q21 alternating nine numbers from given list with circles sums of neighbors, exact optimum endpoint sum20 with witness. | No precise match. |
| Fermat2023Q24 | Official CEMC 2023 Q24 opposite right angles, perimeter224, area2205, integral sides one7; common diagonal yields side-square sum16660, attainable lengths7,91,49,77. | No precise match. |
| Fermat2024Q20 | Official CEMC 2024 Q20 cone base radius half cylinder base and equal height; volume conservation and half-height similar unsubmerged cone yields water depth41/96 of height after removal. | No precise match. |
| Fermat2024Q21 | Official CEMC 2024 Q21 row increments1/column2 on zero3×3 matrix; specified entries exact count vector and total11. | No precise match. |
| Fermat2024Q22 | Official CEMC 2024 Q22 four distinct integers1–10, max ac+bd−ad−bc=64, attained. | No precise match. |
| Fermat2024Q23 | Official CEMC 2024 Q23 similar right triangles, DE=x, BE=AC=y, BC=z, hypotenuse120, x+z=288, xz=y²; length50. | No precise match. |
| Fermat2025Q19 | Official CEMC 2025 Q19 lines y=mx+7,y=2,x=0,y=0, m>0 and trapezoid area3; exact slope4. | No precise match. |
| Fermat2025Q21 | Official CEMC 2025 Q21 ordered positive integer right triangle lengths, area54; complete sides iff9,12,15. | Generic Pythagorean identities distinct; no exact area-specific classification located. |

## Discrete journal problems (10)

| Module | Source and statement fidelity | Public prior-art screening |
| --- | --- | --- |
| CruxMA152 | Crux48(1)p4 cryptarithm DEAD×REAR < READ×DEAR; decimal distinct digits, proof stronger on d≠r. | No precise match. |
| CruxMA153 | Crux48(1)p5 French original, 48(6)p316 solution; rational a,b,x,y and irrational nonnegative √a, cube-root(√a+b)=√x+y; exact rational cube identity. | No precise match. |
| CruxMA154 | Crux48(1)p4, W.J.Blundon2015 P10; removing one of digits1..9 each bag, remaining sum difference divisible4, probability7/27. | No precise match. |
| CruxMA156 | Crux48(2)p61, Heaven and Earth heavenly13; 17 children with even total, any3 ≥14 and any5 ≤25; maximum84, witness. | No precise match. |
| CruxMA159 | Crux48(2)p61, WFNM34(1) South African Olympiad example1c; 5×5 minus corner, straight tromino exact cover impossible. | No precise match. |
| CruxMA168 | Indiana Collegiate2007 P2; positive n with gcd(36,n)+500=lcm(36,n), exact56. | No precise match. |
| CruxMA178 | Crux48(6)p312, Vishak Srikanth; six squares (xy±1),(xz±1),(yz±1), sum2022² impossible. | No precise match. |
| CruxMA186 | Crux48(8)p444, Kansas Collegiate2009 P1; initial1,3 and predecessor subtraction recurrence; six-periodic, sum first2009=2. | Related recurrence, not exact. |
| CruxMA187 | Crux48(8)p444, Alabama team2016 P11; uniform triples of 4×4 grid points, 44 collinear triples out of560, probability11/140. | No precise match. |
| CruxMA188 | Crux48(8)p444, Alabama team2017 P12; sheep/goats/cows positive, two specified offers, exact counts13,7,5. | No precise match. |

MA176 and MA182 strict reserves excluded from selected count.

Crux MA153 candidate: English text extraction ambiguous, French primary p5 https://cms.math.ca/wp-content/uploads/2022/01/Wholeissue_48_1.pdf#page=6 explicitly states cube-root(√a+b)=√x+y and cube-root(a−b²) rational, published solution p316 https://cms.math.ca/wp-content/uploads/2022/06/Wholeissue_48_6.pdf#page=9 explicitly cubes (√x+y) and obtains a−b²=(x−y²)^3. Primary screenshot unavailable in this browser; do not claim English source misprint without visual evidence. The French primary and proof are sufficient for intended exact statement.

## Analysis journal results (10)

| Module | Source and statement fidelity | Public prior-art screening |
| --- | --- | --- |
| BosnjakLipschitzAdditiveGap | DOI10.7153/mia-2024-27-32 Thm3 Eq9, nonnegative a,b, a+b≠0, L-Lipschitz and f(0)=0; rearranged absolute additive gap plus imbalance bound. | No precise match in targeted search. |
| BosnjakPowerMeanReverse | DOI10.7153/mia-2024-27-32 Cor3 Eq17; finite normalized weights, positive compact x range, r≠0 and arbitrary real s; exact absolute powered means difference bound by weighted absolute deviation times maximal endpoint derivative factor. | No precise match. |
| FuruichiGradientMercer | DOI10.7153/jmi-2026-20-03 Thm2.1 and Prop2.1; arbitrary finite normalized nonnegative weights, convex f on interval, endpoint derivative; both bounds and reflected midpoint chain. | Jensen/tangent base lemmas distinct; no precise match. |
| HanBoxedMeanSharpConstant | DOI10.7153/jmi-2026-20-67 Thm2.2/Cor2.3; arbitrary positively weighted GM dominated by diagonal-normalized premean, box sharp iff bound and equality under strict domination off diagonal. | No precise match. |
| IshikawaCosExponentialBound | DOI10.7153/jmi-2026-20-21 Lemma2.2, p342; cos x < exp polynomial with x²,x⁴,x⁶,17x⁸/2520 on 0<x<π/2. | No precise match. |
| IshikawaTangentUpperBound | Same DOI Lemma2.3 p343; exact tan x upper polynomial x+x³/3+2x⁵/15+18x⁷/315 for 0<x<π/12. | Taylor base lemmas distinct, no precise bound found. |
| MaoEllipticCoefficientBound | DOI10.7153/jmi-2025-19-79 Lemma2.3 p1229; exact coefficient R/R1 expressions Eq2.1/2.2 p1226 (k≥9 all arguments in rational branch) > squared gamma-half quotient. | No precise match. |
| SayyariHarmonicPairedMeans | DOI10.7153/jmi-2025-19-51 Thm2.2/2.3/2.6; harmonic reciprocal-affine paired interpolation for finite involutive permutation, convexity, endpoint maxima/midpoint min and Jensen/Mercer-type bounds. | Related convex base theorems distinct; no precise match in corpus. |
| StevicAdjacentLogRatio | DOI10.7153/jmi-2026-20-37 Lemma2 Eqs10–11; exact adjacent log ratios, t>0, k+β>0, stronger real parameter scope. | No precise match. |
| StevicReciprocalLogMonotone | Same DOI Lemma1 Eqs3–4; strict monotonic reciprocal logarithm minus t on t>−β and strict upper bound α/2+β. | No precise match. |

## Axiom studies (20)

| Module | Source and statement fidelity | Public prior-art screening |
| --- | --- | --- |
| BooleanLikeAlgebra | Bucciarelli–Salibra B0–B4 n-ary selector, full interchange and reconstruction; Fin3 model separates constants. | Ordinary binary Boolean algebra differs. No precise match. |
| CausalSite | Christensen–Crane arXiv gr-qc/0410104v2 Def2.2/2.4/2.5, Prop2.6(2–3); explicit corrected A9 nonempty intermediate, arbitrary poset powerset model and literal counterexample. | No precise match; distinct from point causal orders. |
| ChermakPartialGroup | Finite localities I Def1.1, partial word domain, product, contraction, inversion; insertion of unit and inverse domain; additive Int model. | Partial actions/rational group laws different; no exact. |
| DeficientTopologicalMeasure | Butler arXiv1902.02458 finite nonnegative values, compact additivity and inner/outer regularity, monotonicity derived, zero model. | No precise match. |
| FiniteDifferenceStructure | Suppes Def5 finite signed-difference preorder, crossing, reversal and equal adjacent interval; Fin3 model. | No precise match. |
| FuzzyDivergence | Montes et al two-element fuzzy universe specialization, union and intersection contraction, L1 model; derived successive clamp. | Distinct from prior nested similarity. No precise match. |
| FuzzyScalarCardinality | Wygralak finite universe, P1–P3 singleton normalization/monotonicity/disjoint additivity; location invariance and sum decomposition, concrete model. | No precise match. |
| FuzzySpecificity | Marín et al DOI10.1109/TFUZZ.2017.2694803 props2.1–2.3 on two objects; normal antitonicity and crisp singleton maximum; absolute difference model. | No precise match. |
| HjelmslevPlane | PH1–3 with incidence epimorphism and fibers exactly neighboring points/lines; ordinary Fano plane verified as model. | No precise match. |
| InterfaceAutomaton | de Alfaro–Henzinger disjoint input/output/internal labels; internals-free alternating simulation transitive composition, equal alphabets as explicit scope. | Coq work not Lean; no precise match. |
| KronheimerPenroseCausalSpace | Minguzzi Def4.34 causal partial order, irreflexive chronological two-sided ideal; horismos interval property and nontransitivity Nat×Nat model. | No precise match. |
| MultiNormedSpace | Dales–Polyakov arXiv1112.5148 A1–A4, real scalar scope, coordinate norms, permutation, diagonal scaling, padding and duplication (prepend equivalent by permuting); sup norm model. | No precise match. |
| PovertyMeasure | Selected FGT-type focus, normalization, monotonicity, scale and subgroup decomposition laws, two nonnegative incomes and positive poverty line, gap model. | No precise match. |
| PriceIndexTests | Fisher/Diewert selected index tests, 2-commodity positive fixed-basket Lowe index; identity, proportionality, units, reversal, monotonicity and circularity, ratio model and change of reference. | No precise match. |
| ReferentialSuccess | Marín et al DOI10.1109/TFUZZ.2017.2694803 props2.4–2.6; two-object countermodel to Prop3.1 as listed, swap-equivariance sufficient correction. | No precise match. |
| SequentialConvergenceSpace | Fréchet relation of convergence, constant and monotone subsequence; sequential open unions/intersections, eventual-constant model. | Mathlib topological sequential convergence is narrower; no precise match. |
| SpecializationSemilattice | Lipparini arXiv2207.11745, coarser preorder consistent with join; congruence via mutual specialization and Finset Bool model. | No precise match. |
| StallingsPregroup | Holt et al Def2.1 P1–5 plus involution; partial binary domain, cancellation, finite genuinely partial model. | Not Lambek pregroup; no precise match. |
| SuppesFiniteBisection | Suppes Def6 directional weak order and midpoint axioms, immediate adjacent steps, strict endpoints; Fin5 model. | No precise match. |
| SuppesFiniteConjoint | Suppes Def9 finite two-attribute order with independence and adjacent compensation; Fin3×Fin3 additive model. | No precise match. |

Exclusions: QuasiBorelSpace exact public Lean4 library https://github.com/YellPika/quasi-borel-spaces (ICMS2026 also reports existing Lean formalization); author replacing. SimplicialPoset conservatively excluded due public fixed-rank exact principal Boolean interval axiom simplicial at https://github.com/the-omega-institute/trureturing/blob/a835af67c31e2424cddc6d30392785a4f2592e88/D5/S3/Zeros/SimplicialPosetChowRefutation.lean. Ungar gyrogroup exact public Lean3 structure `gyrogroup`/`gyrocomm_gyrogroup` in archived Lean Zulip 2020 https://leanprover-community.github.io/archive/stream/113489-new-members/topic/Denoting.20element.20of.20a.20group.html and https://leanprover-community.github.io/archive/stream/113489-new-members/topic/gyro_mul_left_inj.html. DifferentialPoset exact `DifferentialGraph` LeftToSolve mo-376320 https://lefttosolve.com/p/mo-376320. Ptolemy metric four-point inequality already used as exact Lean premise in https://github.com/aliuyar1234/proper-geodesic-ptolemy-cat0-lean4 (author description https://www.aliuyar.dev/math/proper-geodesic-ptolemy-cat0/). CrossMonotonicCostSharing author reports exact CSLibFrontier. Further candidate source/proof checks pending.

## Independent errata

Stević DOI10.7153/jmi-2026-20-37, p617 visual screenshot confirms Lemma3 Eq18 0<f_{β,k−1}(t)<f_{β,k}(t) for k≥2,t>0 and Eq22 ends >0 in factor containing jβ. Earlier p614 β>−1. Exact nonboundary counterexample β=−1/2,t=1/4,k=3: the f_{β,2} numerator is 2 log(7/6)−log(3/2)=log(49/54)<0 and denominator log(3/2)−log(7/6)>0, thus f₂<0, no f₁ domain problem needed. Verified corrected sharp uniform positivity iff β≥0 for each real k≥2 (hence integers) with β>−1; numerator derivative exactly (β+t)/((k+β+t)(k−1+β+t)), positive for β≥0,t>0, negative on 0<t≤−β for negative admitted β via strict decrease from zero. Root independent strict source SHA256 f16e6e642bf72dd7925fe0dc359ca71e962da3c03250ec5a3e5b54c87df32794 matches, five standard reports; `ERRATA_STEVIC_POSITIVITY.md` scope accurate. Not a repair of all monotonicity/limit assertions of Lemma3. The original definition only states k≥2 (f₁ index issue), positivity of f_{k−1} addressed k≥3. Separate companion not counted.

Jyothi/Ravi/Lakshmi DOI10.7153/jmi-2026-20-45 Thm2 Eq19 candidate withdrawn: original PDF screenshot p764 shows ≤ orientation, so proposed f=1/x counterexample was extraction misread, not a verified error.

CausalSite: primary arXiv v2 PDF images pp4–5 independently confirm A9 only A,C nonempty, D not restricted; Def2.4 path members must be nonempty, and Def2.5 requires some member of refinement contained in B. Example2.8 powerset of any poset with strict universal pair order, including two-point chain 0<1. Then A={0}, C={1}, D=∅ satisfy literal A9 antecedent, but no nonempty strictly intermediate region exists; a length-one path cannot refine to required nonempty path. Adding D nonempty to trigger repairs this example generally: B is set of points strictly between every endpoint pair, any nonempty path member lies in B, empty path refines to one containing D. CausalSite.lean model implements repaired A9 for arbitrary partial order and literalTrigger, noLiteralCompletion for Bool chain; source checked visually. Not claiming author confirmation or all applications repaired.

ReferentialSuccess: accessible university author PDF text (DOI10.1109/TFUZZ.2017.2694803, pp5–6 printed; screenshot unavailable) shows all three RS1–RS3 properties, Prop3.1 universally asserting greater membership implies greater score, proof asserting equality under swapping object memberships but no stated relabel invariance (full-text searches permutation/symmetric negative). Two-object model R_x=x(1−y), R_y=y²(1−x) satisfies normalization iff crisp target singleton, vanishing when target degree0, monotonic own target/antitone other, range[0,1]. With x=1/2, y=3/5, R_x=1/5>R_y=9/50 though x<y. Swap-equivariance suffices as formalized in ReferentialSuccess.lean; missing hypothesis relative to the explicitly stated three laws, not a claim the intended semantics excludes symmetry. No general claim about subsequent propositions.

Suppes: source scan p60 (PDF page17), proof of Theorem3, independently visually checked: intermediate midpoint equation printed with minus where sum is necessary; next recurrence agrees with sum. Numbers 3,2,1 demonstrate printed equation false but sum holds. Separate companion SuppesMidpointSign.lean SHA256 fe9cd4096d64f011bbcfe6aef3bf5c7eb528b31d99e655c955ea449e520bc0ca, 3 strict standard-dependency reports confirmed. Typographical correction only, not refutation of representation theorem.

Bošnjak et al DOI10.7153/mia-2024-27-32 Cor1 p475 Eqs11–12: visually checked original derivative supremum over [a,b], not [0,a+b]. With convex differentiable f(t)=t⁶, a=1,b=2, exact derivative supremum192, gap664 exceeds512; Eq12 left-hand side negative, RHS nonnegative. Local repair bound derivative over [0,a+b] and derive Lipschitz on that interval by MVT, apply established Thm3 and convexity. Subsequent root strict recheck accepted the separate companion BosnjakCorollaryInterval.lean, SHA256 20d1ec7d2ba74df5f1152cea5e7a07ff2bcc937c1b34c45757c09a7561a9ae14, four standard dependency reports, EXIT=0. Main Thm3 unaffected; companion not counted.

## Final mechanical consistency

Exact selection.tsv and module_hashes.tsv group counts: 10 number/algebra, 10 geometry/contest, 10 discrete journal, 10 analysis journal, 20 axiomatic frameworks; 60 selected main sources and 60 staged Batch09 .lean files. All exact table names match staged modules. SHA256 checked against actual original/staged source bytes and root per-file SHA256 record for every selected module. Root strict logs: 12 number, 27 geometry, 16 discrete, 13 analysis, 65 framework reports, **133 total**; dependencies only propext (112 reports), Quot.sound (100 reports), Classical.choice (87 reports), or none. No errors/warnings, sorryAx, Lean.ofReduceBool, source-level axiom/sorry/admit or native_decide in selected modules. Source review finds author restatements and links rather than copied third-party Lean source or extended paper passages; scope of selected and corrected definitions disclosed. Separate Stević (5 reports), Suppes (3 reports), and Bošnjak (4 reports) companions independently match audited hashes, excluded from main count. CausalSite and ReferentialSuccess contain checked models/counterexamples in main framework modules; not counted again.

Integrated baseline plus Batch09: **502 main modules**, build completed successfully (EXIT=0, 3374 jobs in BUILD_final502.txt). No exact prior public Lean statement located within the bounded searches for the accepted 60; no guarantee of global absence or a first proof. Candidate exclusions and narrowly scoped errata explicitly recorded above.

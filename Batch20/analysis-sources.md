# Exclusions / reserves

- Jekl MIA28-42 Theorem2 parabolic trigonometric antiderivatives: partial additional candidate moved to reserve, not counted.
- MIA29-21 geometrically convex integral refinements and MIA28-38 other lemmas were not counted among the eight core entries; separate supplement selected independently by root's other workers.
- Dragomir–Garayev Theorem1 other inequalities (2.2)–(2.3) not included; selected exact Eq(2.1) only. Proposition3 Eq(4.12) not counted.
- Guerrini et al. JMI20-60 Theorem5.3 Eq(7) verified source mistake, separate uncounted companion, not included as a true published statement.
- No direct specialized restatement of an earlier accepted theorem is counted, no unverified draft counted.


---

# Batch20, eight core targets: bounded prior Lean screen (2026-12-27 UTC)

Against the 1102-module local baseline through Batch19, pinned Mathlib, miniF2F, ProofNet, Compfiles, canonical 140214 Workbook+Plus including wanted or sorry statements, and public web exact-DOI/title/named-formula queries with Lean/GitHub/ATLAS/Trough/CSLibFrontier/Pith, no same exact prior statement or direct strong coverage was located in the searched material. This is bounded evidence only, not global proof of priority or firstness. Each mathematical claim is already published in its cited mathematical source.

Queries:
- "10.7153/mia-2026-29-13" Lean GitHub generalized polylogarithm Turan; Lean "polylogarithm" "Turan" OR "Mishra" site:github.com.
- "10.7153/jmi-2025-19-87" Lean theorem Ren transformed convexity endpoint inequality.
- "10.7153/jmi-2026-20-53" Lean ATLAS Trough Euclidean numerical radius.
- "10.7153/jmi-2026-20-66" Lean pseudo inverse iteration Horvath; Lean theorem pseudo-inverse Horvath averaging numerical radius ATLAS Trough CSLibFrontier Pith.
- "10.7153/jmi-2026-20-56" Lean formalization rhombic radius Moradi.
- "10.7153/mia-2025-28-38" Lean Phung Huy logarithmic sign Kantorovich.

Public results included original papers and bibliographic related literature, not same Lean statements. Generic Cauchy–Schwarz, convexity, norm bounds, geometric-series and derivative facts used by the proofs are established facts, not counted independently.

Local named/source search and full Workbook formula screens recorded in workbook-screen.log and local-screen.log. Canonical Workbook SHA 577430f83caf094f1d9b99c9a3d18d92130fa21e74939d1b528b39c1927a7b0c, 140214 records. The two Workbook hits for Kantorovich concern the familiar weighted product-of-sums inequality, not the logarithmic sign lemma. Other broad log/power hits are unrelated. No exact source DOI or named formula matches in the local repository/corpora search.


---

# Batch20 analysis: eight core independent journal statements

These are independently written Lean formalizations of previously published mathematical statements, not newly discovered mathematical results. No publisher PDF, image, or extended source prose is redistributed. The two supplemental journal results, if accepted by root, have separate manifests from their own authors.

| Module | Primary published location | Exact target and proof scope |
|---|---|---|
| MishraPolylogBounds | [Mishra–Swaminathan, MIA29 (2026), Cor.4, Eq(22), p229](https://files.ele-math.com/articles/mia-29-13.pdf#page=11), DOI 10.7153/mia-2026-29-13; series Definition2 Eq(2) p221 | Generalized normalized polylogarithmic series Φ_{p,q}(a,b;x) with positive p,q, a,b>1 and x∈(0,1), both source bounds x≤Φ≤(1+a)^p(1+b)^q x/(1−x). The naturally indexed term k models source index k+1; coefficient powers of positive ratios equal the generalized binomial-factor quotient by real power division. Actual infinite sums and summability proved, no truncation approximation. |
| MishraPolylogTuran | [same paper, Theorem4 Eqs(24)–(25), p232](https://files.ele-math.com/articles/mia-29-13.pdf#page=14) | Both Turán inequalities in the p and q parameters of the exact same normalized series, with a,b,p,q>0, x∈(0,1). Finite Cauchy–Schwarz of series terms and passage to genuine infinite sums. Not a consequence of the separate Cor4 bound. |
| RenTransformedEndpointGap | [Ren, JMI19 (2025), Theorem3.1 Eqs(3.1)–(3.2), pp1386–1387](https://files.ele-math.com/articles/jmi-19-87.pdf#page=12), DOI 10.7153/jmi-2025-19-87 | Full two-sided transformed convexity gap at either endpoint partition, for convex nonnegative f, increasing convex postcomposition F on convex domain containing each displayed argument, positive integer m. Derive the two-dimensional weak submajorizations using convex interpolation, then monotone convex comparison; reflect x↦1−x for the other endpoint. Continuity not needed for finite inequalities. |
| HorvathPseudoInverseIteration | [Horváth, JMI20 (2026), Lemma4 pp1113–1114](https://files.ele-math.com/articles/jmi-20-66.pdf#page=7), DOI 10.7153/jmi-2026-20-66, predefinitions p1108 | Average a strictly increasing self-map of [a,b] and its pseudo-inverse at each stage; both sequences converge uniformly to identity with explicit error (b−a)/2^n. PInv uses the defining graph implications from source lower/upper inverse bounds: f(x)<t implies x≤g(t), t<f(x) implies g(t)≤x. For a map into [a,b] these inequalities characterize the same pseudo-inverse bounds (using endpoint convention). With supplied sequences of such pairs, derive monotonicity of pseudo-inverses, strictness of averaged maps, two-sided graph sandwich, contraction and uniform convergence. No continuity of original increasing map assumed. |
| DragomirWeightedRadiusUpper | [Dragomir–Garayev, JMI20 (2026), Theorem1 first inequality Eq(2.1), p890](https://files.ele-math.com/articles/jmi-20-53.pdf#page=6), DOI 10.7153/jmi-2026-20-53 | Exact weighted Euclidean numerical-radius squared estimate: w²_e,ν(A,B)≤max{ν,1−ν}w²(A−B)+w(A)^{2(1−ν)}w(B)^{2ν}. Generalized to any nonempty family of complex scalar evaluations, including all unit-sphere operator inner products. LUBs explicitly represent source squared radii and radius of difference. Reverse weighted arithmetic-geometric inequality derived via convexity of exponential, then norm bound and supremum. No claim of additional operator-power inequalities Eq(2.2)–(2.3). |
| DragomirWeightedRadiusInterpolation | [same paper, Proposition1 Eqs(4.1)–(4.3), pp897–899](https://files.ele-math.com/articles/jmi-20-53.pdf#page=13) | Full square-root weighted interpolation, midpoint estimate and normalized integral bounds of weighted Euclidean numerical radius; general nonempty-family interpretation valid for actual operator evaluation family. Source normalized average over [ν1,ν2] written equivalently as integral over unit affine coordinate (and valid for ν1=ν2 as well), with analytic integrability explicit. Derive pointwise interpolation from square-root subadditivity and LUB, symmetric integration for lower bound, integral sqrt t=2/3 for upper. Different proposition from pointwise radius upper inequality (2.1). |
| MoradiComplexRhombicPhase | [Moradi–Aldabbas–Sababheh, JMI20 (2026), Lemma6 p963](https://files.ele-math.com/articles/jmi-20-56.pdf#page=13), DOI 10.7153/jmi-2026-20-56 | Exact maximum of norm α(a+b)+β(a−b)/i over real α²+β²=1 is ‖a‖+‖b‖. Stronger IsGreatest (actual attainment), constructed via half difference of arguments, phase alignment and triangle inequality. This is the scalar extremum underlying rhombic numerical radius, not a claim about other operator theorem. |
| PhungHuyLogarithmicSign | [Phung–Huy, MIA28 (2025), Lemma2.6 p629](https://files.ele-math.com/articles/mia-28-38.pdf#page=7), DOI 10.7153/mia-2025-28-38 | ψ(x)=x(log x)²−2x log x+2x−2 has ψ(x)<0<ψ(y) for 0<x<1<y. Direct derivative ψ′=log²x, positive on each relevant open interval, strict monotonicity up to endpoints. This verifies the exact stated lemma (source proof's transformed derivative vanishes only at t=0, handled correctly here). |


---

# Independent Batch20 journal supplement
Tran Dinh Phung and Duong Quoc Huy, *Sharp improvements to the Young inequality with the Kantorovich constant and applications*, Mathematical Inequalities & Applications 28(4) (2025), pp.623–639. Exact [publisher PDF](https://files.ele-math.com/articles/mia-28-38.pdf), [DOI](https://doi.org/10.7153/mia-2025-28-38), Lemma 2.8, printed p.631 (PDF page9). The separate Lemma 2.6 in this same source is already handled by a different Batch20 file; not duplicated here.

Let u=2x/(1+x) and f=x−1−2u^(3/2)log u. Exact source sign theorem: for 0<x₁<1<x₂, f(x₁)<0<f(x₂). Independent proof: write t=√u, g(t)=t−1/t−2log t, whose derivative (t−1)^2/t^2 is nonnegative and g(1)=0. Exact algebraic decomposition f=(x−1)^3/(1+x)^2+2t³g(t) gives both strict signs. No source auxiliary lemma or unproved premise used. All real powers in the statement are actual Real.rpow, as the original source.

## Bounded novelty review
Searched DOI, authors and title + Lemma2.8 and Kantorovich/2x/(1+x)/3/2 logarithm exact mathematical fingerprint with Lean/formalization terms on public web indexes (GitHub, ATLAS, Pith, LeftToSolve, omega). No exact public Lean theorem or stronger direct statement found. Full fixed corpus script and output attached: Workbook+Plus 140214 canonical records, Mathlib 6305, baseline 1102, miniF2F 492, Compfiles 683, ProofNet 131 Lean + 99884 JSONL. One broad Workbook fingerprint hit index52920 is 1/x−2x/(1+x)+(3/2)log x≥0 (different logarithmic argument, different expression, global nonnegative bound rather than this transformed rpow sign split); it is not a direct precise match. All other corpus hits zero. Same-paper Batch20 Lemma2.6 uses x·(log x)^2−2x·log x+2x−2, not the present lemma. Bounded public screening, not world-first certification.

| Module | Primary source | Verified mathematical target |
|---|---|---|
| PhungHuyKantorovichAuxiliarySign | [Phung–Huy Lemma 2.8, MIA 28 (2025), p631](https://files.ele-math.com/articles/mia-28-38.pdf#page=9) | Exact transformed rpow-log sign split for 0<x<1 and x>1, via independent decomposition and derivative. |


---

# Journal study

János Tóth, Ferdinánd Filip, Szilárd Svitek, Zuzana Vaclaviková,
*Characterization of Monotone Sequences of Positive Numbers Prescribed by Means*,
Mathematics 13(5) (2025), article 696, [DOI 10.3390/math13050696](https://doi.org/10.3390/math13050696).
[Rendered journal PDF p.6](https://pdfs.semanticscholar.org/7c78/0a2b916554ac8edb374202b2dbbf5fc995a6.pdf#page=6)
visually checked the statement of Theorem 2(i) as well as the geometric comparison; p.7 Eq.(2) is the pointwise geometric bound.

Scope: the displayed conclusion of Thm 2(i), for arbitrary positive real exponent alpha:
the infinite sum of a positive K-sequence with a1>a2 and geometric lower bound on K is bounded by a1^(2α)/(a1^α−a2^α). We explicitly prove summability, so the Lean totalized tsum cannot conceal divergence. Index 0 in Lean corresponds to source index 1. We do not claim the separate exponent of convergence/limsup statement. The mean's upper internality is unnecessary for this proof, so the formal hypothesis only demands the source's lower bound and recurrence. Positive geometric-mean comparison implies adjacent ratios nonincreasing, and induction gives the geometric majorant; use Mathlib real-rpow monotonicity and the geometric series.

Public searches: full title with Lean/formalization/GitHub, DOI math13050696, K-sequence/geometric mean and Lean, Toth monotone sequences means Lean4/Pith; only mathematical article and source literature surfaced. Pinned mature Mathlib geometric/real-power series tools are reused, not claimed as new. Independent source-specific proposition, not a new general foundational theorem.

| Module | Primary source | Verified mathematical target |
|---|---|---|
| TothMeanSequencePowerSeriesBound | [Tóth et al. Thm 2(i)](https://doi.org/10.3390/math13050696) [PDF p6](https://pdfs.semanticscholar.org/7c78/0a2b916554ac8edb374202b2dbbf5fc995a6.pdf#page=6) | Arbitrary positive real exponent power sum bound, geometric domination and summability for positive decreasing-seed K-sequences. |


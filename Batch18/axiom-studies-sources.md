# Batch18 specialized source-framework studies

All assumptions are local Lean structure fields or explicit hypotheses. These are independently written, scoped studies of mathematical source frameworks, not proofs of their axioms or claims to have reproduced every theorem of the original papers.

| Module | Primary source and exact scope | Derived content / witness |
|---|---|---|
| BordaMeanDichotomy | Brandl–Peters, *An axiomatic characterization of the Borda mean rule*, [DOI](https://doi.org/10.1007/s00355-018-1167-8), §2 and §7. Centered Borda-score vector representation, arbitrary candidate type; not full preference-profile characterization. | Reinforcement of all common dichotomies, no opposing common output, three-candidate score example with two distinct tied outputs. |
| BosmansOzturkRayEnvy | Bosmans–Öztürk, *An axiomatic approach to the measurement of envy*, [DOI](https://doi.org/10.1007/s00355-017-1082-4), Proposition 2, numerical elementary envy representation on positive ray-utility values, strictly increasing transformation in positive-envy region. | Comparison equivalence by cross-multiplication for positive-envy cases; explicit linear transform model. |
| DelacretazSizeEnvy | Delacrétaz, [January 2019 manuscript](https://daviddelacretaz.net/wp-content/uploads/2019/01/DDelacretaz-SMMS-Jan19.pdf#page=13), Axiom 1, finite capacity-feasible allocation with strict preference and object priority-derived envy; sizes one/two. Does not assert the K-bounded or non-waste axioms. | Characterization by excluding envy from singles and of doubles, no two consecutive envy edges; capacity-feasible two-agent model with actual one-way envy, hence not ordinarily envy-free. |
| EellsFitelsonConfirmation | Eells–Fitelson, [Symmetries and Asymmetries in Evidential Support](https://fitelson.org/confirmation/symmetry.pdf), symmetry criteria HS, ES, CS, TS; Boolean complementary hypotheses/evidence. These are optional mathematical symmetry tests, not a claim the authors endorse all of them. | HS and ES imply TS; one-parameter classification on Boolean truth-polarities and nonzero concrete table. |
| EstebanRayDiscretePolarization | Esteban–Ray, [On the Measurement of Polarization](https://pages.nyu.edu/debraj/Courses/Readings/Esteban%20Ray94.pdf), §3.1.2 pp830–831 and Eq(1), identity–alienation model on two groups, plus α=1, K=1 instance of Eq(3). Global continuous extensions are explicit stronger domain convention. | Strict increase under strictly increasing alienation distance, valid concrete framework; factorization and unique maximum at balanced population. Not the characterization theorem (known correction: [Kawada–Nakamura–Sunada 2018](https://doi.org/10.1016/j.econlet.2018.05.011)). |
| FieldsOkAbsoluteMobility | Fields–Ok, [The Meaning and Measurement of Income Mobility](https://ecommons.cornell.edu/server/api/core/bitstreams/360821fb-1630-4dee-b78d-c60f83855ff6/content#page=11), Axiom 2.7, two-person contribution independence with nonnegative incomes, zero immobility and anonymity. Does not claim general characterization of all ℓᵖ measures. | Exact individual contribution additivity; concrete sum-of-absolute-movements model. Distinct from Shorrocks transition matrix. |
| FosterHartOperationalRiskiness | Foster–Hart, [An Operational Measure of Riskiness](https://math.huji.ac.il/~hart/papers/risk090512.pdf), [DOI](https://doi.org/10.1086/644840), Eq(1), equal-probability binary gamble with gains larger than losses. | Exact logarithmic threshold iff a*b/(a−b), numerical example. Distinct from Aumann–Serrano CARA exponential criterion. |
| KMMSmoothAmbiguity | Klibanoff–Marinacci–Mukerji, *A Smooth Model of Decision Making under Ambiguity*, [DOI](https://doi.org/10.1111/j.1468-0262.2005.00640.x), two equally weighted prior-expected-utility values, increasing midpoint-concave ambiguity transformation (ambiguity-averse specialization). | Ambiguity-aversion mean equalization and strict monotonicity, linear model. Not general representation theorem. |
| MeilaPartitionAlignment | Meilă, [Comparing Clusterings – An Axiomatic View](https://www.cs.columbia.edu/~verma/classes/uml/ref/clustering_comparing_axiomatic_view_meila.pdf#page=4), A1–A3 lattice alignment, bounded join semilattice with metric triangle inequality. Variable-population convex additivity and scale A4/5 not asserted. | Endpoint bound, diameter bound, order-chain difference; Boolean two-partition concrete model. Distinct from prior clustering quality measure. |
| PlataComonotoneGini | Plata-Pérez–Sánchez-Pérez–Sánchez-Sánchez, [An elementary characterization of the Gini index](https://doi.org/10.1016/j.mathsocsci.2015.01.002), §§3–4, ordered two-person normalized simplex after scale invariance and symmetry, standardization and comonotone affine separability. | Unique normalized Gini score 1/2−x and concrete unequal distribution. |
| SmetsPignisticTransform | Smets, [Constructing the Pignistic Probability Function](https://iridia.ulb.ac.be/~psmets/Pignistic_Transformation.pdf), closed-world two-atom frame, affine transformation and three categorical masses (one singleton A, B or whole frame). | Exact formula p(A)=a+c/2, checked concrete transform; not Dempster combination. |
| WoegingerWIndex | Woeginger, [A symmetry axiom for scientific impact indices](https://sci2s.ugr.es/sites/default/files/files/TematicWebSites/hindex/Woeginger2008b.pdf), Theorem 4.3 and §6, Ferrers diagrams within 2×2 square, restricted A2/S/C, monotonicity and zero normalization. | Unique w-index on all six partitions, verified model and hook score 2. Distinct triangular criterion, not Hirsch square or maximum citation. |



# Indexed public prior-art screen

Bounded searches 2026-12-27 (UTC); no assertion about unindexed/private work. Exact and alias queries paired with Lean4/formalization/GitHub/Pith and indexed CSLibFrontier, ATLAS/Trough; local fixed corpus search separately recorded. General existing mathlib real algebra, finite structures and tactics are dependencies, not claims of novelty for those underlying results.

- "Foster-Hart" riskiness Lean formalization; "smooth ambiguity" Klibanoff Lean formalization: primary source and related model articles, not exact Lean declarations. AumannSerranoCARARiskiness earlier module differs in exponential versus logarithmic criterion.
- "Meilă" "variation of information" Lean; related Graph Sensitive Indices (Pith 1411.7582), Graph-Informed Distance Metrics (2607.27689) and pyvoi Python not exact formal model of A1–A3.
- "Fitelson" confirmation symmetry Lean: author's projects page references Lean for unrelated logical proof work, not exact confirmation criteria; source original symmetry table. 
- "Fields Ok" mobility Lean, "Esteban Ray" polarization Lean: literature/Python, no exact framework found; prior Batch14 Montalvo–Reynal-Querol split-boundary Errata concerns different source equal-alienation splitting property, not §3.1.2 general I/a/T framework. The Esteban–Ray paper's characterization has a published non-Lean correction (DOI 10.1016/j.econlet.2018.05.011); no new error claim.
- "Borda mean rule" Lean, "size envy-free" Delacrétaz Lean: source papers; public fair-division EFX work is different, as is ordinary Borda winner rule. Borda mean returns all above/below-zero dichotomies, not top candidate.
- "ray utility" envy measure Lean; no matching exact framework found, unlike standard envy-free allocation.
- "Gini index" "comonotone" Lean: source mathematical paper; Gini computations in statistics software and ordinary impurity not exact normalized comonotone axiom characterization.
- "pignistic transformation" "pignistic probability" Smets Lean: literature and Pith 2504.18085/2506.02492/2501.06201/2412.02130 discuss applications, no corresponding exact Lean representation found in results. Existing DempsterMassFunction concerns credal mass, not the affine decision transformation.
- "w-index" Woeginger Lean: citation software, scholarly sources, earlier h-index and maximum-index in baseline are distinct. This proof models triangular 2×2 domain, not the full arbitrary-length theorem.

Pith related "Higher-Order Ambiguity Attitudes" arXiv2501.13143 describes an extended ambiguity-prudence framework, not an observed Lean implementation in indexed page. Prior-art conclusion bounded to actual searched sources.


# Local bounded prior-art screen

Workbook/Plus rows: 140214; SHA-256: 577430f83caf094f1d9b99c9a3d18d92130fa21e74939d1b528b39c1927a7b0c
Code files: baseline: 982, Mathlib: 6305, ProofNet: 131, miniF2F: 492, Compfiles: 683

Matches below are lexical hits, not automatic exact duplicates.

## BordaMeanDichotomy
Regex: `Borda.{0,12}(?:mean|dichotom)|(?:mean|dichotom).{0,12}Borda`
- baseline: 0 files
- Mathlib: 0 files
- ProofNet: 0 files
- miniF2F: 0 files
- Compfiles: 0 files
- Workbook/Plus: 0 rows

## BosmansOzturkRayEnvy
Regex: `Bosmans.{0,25}(?:Ozturk|Öztürk)|ray.{0,8}utility|elementary.{0,8}envy`
- baseline: 0 files
- Mathlib: 0 files
- ProofNet: 0 files
- miniF2F: 0 files
- Compfiles: 0 files
- Workbook/Plus: 0 rows

## DelacretazSizeEnvy
Regex: `Delacr[eé]taz|size.{0,6}envy`
- baseline: 0 files
- Mathlib: 0 files
- ProofNet: 0 files
- miniF2F: 0 files
- Compfiles: 0 files
- Workbook/Plus: 0 rows

## EellsFitelsonConfirmation
Regex: `Eells.{0,20}Fitelson|evidential.{0,10}support|hypothesis.{0,10}symmetry`
- baseline: 0 files
- Mathlib: 0 files
- ProofNet: 0 files
- miniF2F: 0 files
- Compfiles: 0 files
- Workbook/Plus: 0 rows

## EstebanRayDiscretePolarization
Regex: `Esteban.{0,12}Ray|identity.{0,8}alienation|effective.{0,8}antagonism`
- baseline: 0 files
- Mathlib: 0 files
- ProofNet: 0 files
- miniF2F: 0 files
- Compfiles: 0 files
- Workbook/Plus: 0 rows

## FieldsOkAbsoluteMobility
Regex: `Fields.{0,8}Ok|individualistic.{0,8}contribution|absolute.{0,10}mobility`
- baseline: 0 files
- Mathlib: 0 files
- ProofNet: 0 files
- miniF2F: 0 files
- Compfiles: 0 files
- Workbook/Plus: 0 rows

## FosterHartOperationalRiskiness
Regex: `Foster.{0,10}Hart|operational.{0,10}riskiness`
- baseline: 0 files
- Mathlib: 0 files
- ProofNet: 0 files
- miniF2F: 0 files
- Compfiles: 0 files
- Workbook/Plus: 0 rows

## KMMSmoothAmbiguity
Regex: `smooth.{0,8}ambiguity|Klibanoff`
- baseline: 0 files
- Mathlib: 0 files
- ProofNet: 0 files
- miniF2F: 0 files
- Compfiles: 0 files
- Workbook/Plus: 0 rows

## MeilaPartitionAlignment
Regex: `Meil[aăá].{0,20}(?:partition|variation|cluster)|variation.{0,8}of.{0,8}information|lattice.{0,8}alignment`
- baseline: 0 files
- Mathlib: 0 files
- ProofNet: 0 files
- miniF2F: 0 files
- Compfiles: 0 files
- Workbook/Plus: 0 rows

## PlataComonotoneGini
Regex: `Plata.{0,10}P[eé]rez|comonotone.{0,10}separab|Gini.{0,8}(?:index|coefficient)`
- baseline: 0 files
- Mathlib: 0 files
- ProofNet: 0 files
- miniF2F: 0 files
- Compfiles: 0 files
- Workbook/Plus: 0 rows

## SmetsPignisticTransform
Regex: `pignistic|Smets.{0,12}transform`
- baseline: 0 files
- Mathlib: 0 files
- ProofNet: 0 files
- miniF2F: 0 files
- Compfiles: 0 files
- Workbook/Plus: 0 rows

## WoegingerWIndex
Regex: `Woeginger|w.{0,2}index`
- baseline: 6 files
- Mathlib: 27 files
- ProofNet: 0 files
- miniF2F: 0 files
- Compfiles: 3 files
- Workbook/Plus: 1 rows

The broad w-index alias regex intentionally surfaced lexical noise, e.g. “two index”, “we index”, group-theoretic index, and Woeginger's authorship of IMO 2000 P3. The two baseline Woeginger citations are HirschIndexAxioms (square) and MaximumCitationIndex (maximum); neither is the w-index's triangular partition criterion. No exact target located. Batch14 Montalvo–Reynal-Querol Errata lies outside the 982 counted main modules but was separately inspected; it handles a split-boundary property of a different source, not Esteban–Ray's general identity-alienation framework.


# Screening exclusions
- Yitzhaki individual deprivation: not advanced because prior GroupDependentDeprivation covers closely related framework, even though its source has a separate axiom characterization.
- Baker–Thompson airport cost allocation: close to prior SerialCostSharing in two-agent scope.
- Common Hellinger/Kendall/Kemeny metrics: not pursued because prior exact public overlap likely; Kendall already excluded in earlier batch.
- Original full Esteban–Ray characterization theorem: not claimed; published counterexample and correction (Kawada et al. 2018) already exists. Underlying source model and special α=1 representation considered separately.


# Batch18 supplemental mathematical frameworks (8)

Original Lean source, not extracted third-party code. All laws are explicit hypotheses/structure fields, not added global axioms. Earlier unselected Batch17 reserve names CentralReversibleRing and WeakSymmetricRing were freshly authored after cold reset, not claimed identical to old hashes. Re-check actual strict logs and SHA256SUMS before including. All source links below point to the original article, author manuscript or journal landing page.

| Module | Primary source | Exact scope and formal results |
|---|---|---|
| CentralReversibleRing | [Köse, Üngör, Halıcıoğlu, Harmancı (2014), A generalization of reversible rings, pp43–48](https://doi.org/10.22099/IJSTS.2014.1903) | Associative unital ring: ab=0 implies ba commutes with every r. Derive central idempotents and direct finiteness. Reduced-ring reversibility is a general comparison fact, not attributed to this extra assumption. Model Z/4Z with a nonzero nilpotent. |
| WeakSymmetricRing | [On Nilpotent Elements, Weak Symmetry and Related Properties of Skew Generalized Power Series Rings, Symmetry 2024 §4](https://doi.org/10.3390/sym16121693) | abc nilpotent implies acb nilpotent, as in source credit Ouyang–Chen 2010. Derive cyclic nilpotence, all permutations of three factors, reduced specialization and Z/4Z model. Distinct from Batch14 generalized weakly symmetric ring, whose premise is abc=0. |
| CentrallyEssentialRing | [Markov–Tuganbaev, Centrally essential rings](https://doi.org/10.4213/dm1486) and [Rings Which Are Essential over Their Centers](https://arxiv.org/abs/1712.02133) | Unital associative variant: every nonzero x has central multiplier c with nonzero central product xc, implying c≠0. Prove off-diagonal vanishing, all idempotents central, auxiliary centrality criterion for invertible central multiplier; nonzero nilpotent commutative example. |
| MasonReflexiveRing | [Zhao–Zhu–Gu, Reflexive rings and their extensions, Mathematica Slovaca 2013 63(3), 417–430](https://doi.org/10.2478/s12175-013-0106-5) | Source's universal aRb=0 implication bRa=0. Semiprime implication, reversible iff reflexive on semicommutative rings, product closure and non-domain model Z/4Z×Z/3Z. |
| BitransitiveDigraph | [Das–Ghosh–Ghosh–Sen, Oriented bipartite graphs and the Goldbach graph, Defs2.2–2.3](https://doi.org/10.1016/j.disc.2021.112497) | Oriented bipartite relation, all length-three walks shortcut. Recursive odd/even walk predicates represent every positive odd/even finite walk; prove odd shortcut, even contraction and absence of closed directed walks. Increasing unlike-parity Nat model, nontransitive as ordinary relation. Not a locally semicomplete digraph. |
| C_BhaskarRaoDesign | [Hurd–Sarvate, On c-Bhaskar Rao designs, JSPI 90 (2000), 161–175](https://doi.org/10.1016/S0378-3758(00)00112-9) | Generalized balanced signed incidence: entries −1/0/1, constant row and column support and pairwise support λ, dot product c allowed nonzero. Derive λ−c=2·opposite signs and −λ≤c≤λ. Explicit genuinely incomplete 3×9 array with r=6,k=2,λ=3,c=1. Not ordinary c=0 orthogonal or simple BIBD theorem. |
| SignedTotalDomination | [Henning, Signed total domination in graphs, Discrete Math 278 (2004), 109–125](https://doi.org/10.1016/j.disc.2003.06.002) | Finite symmetric loopless Boolean adjacency, ±1 vertex labels, open-neighborhood sum at least one. Regular graph weighted sum lower bound by double counting; exact complete-graph criterion and nonconstant K4 example. No ordinary or Roman domination or military application. |
| StrongExternalDifferenceFamily | [Huczynska–Jefferson–Nepšinská, Strong external difference families in abelian and non-abelian groups, Def2.1(ii), Prop2.3 and Prop2.5(1)](https://doi.org/10.1007/s12095-021-00473-3) | Additive abelian specialization, positive block size, at least two disjoint equal-sized blocks, multiplicity counted by ordered pairs rather than distinct differences. Exact necessary parameter equation and cardinal bound, explicit nontrivial (5,2,2,1) model (the k=2 source family). Pure combinatorial proof, not cryptography implementation. |

All concrete examples are internally computed by Lean kernel tactics, not accepted as unproven assumptions. Exact source statements use self-written representations; no claim to newly discovered mathematics.


# Bounded prior-art screen, 2026-12-27

Searched current 982 baseline modules, pinned Mathlib source, complete canonical Workbook/Plus 140214 records, CompFiles, miniF2F and ProofNet for names and alternate forms (central reversible, weak symmetric/nil-semicommutative, centrally essential/essential over center, reflexive rings/Mason's reflexivity, bitransitive/bi-transitive directed bipartite, c-Bhaskar Rao/generalized balanced matrices, signed total dominating function, SEDF/strong external difference family). Exact named results not located. Public web queries used exact framework/title and Lean/Lean4/theorem prover/Pith/GitHub/ATLAS/CSLib/AFTD. Ordinary math papers do not constitute formal Lean prior. Screen is bounded, not global novelty guarantee.

Exclusions:
- ZeroDifferenceBalanced excluded after search under partitioned difference family found [arXiv:2608.28133](https://arxiv.org/abs/2608.28133) explicitly Lean-checked bent-partition fine-cell counting and related ZDB property. Although narrower, conservative exclusion rather than risk directly covered formal framework; signed total domination is replacement.
- Dacey spaces excluded after [arXiv:2612.03221](https://arxiv.org/abs/2612.03221) surfaced Lean-checked interval orthogonality with exact orthoclosed-space criterion.
- Locally bipartite graph excluded after [Ali Uyar, Eight Classical Graph Conjectures in Lean 4](https://aliuyar.dev/papers/math/graph-conjectures-lean-partial-results.pdf) explicit stronger locally bipartite graph framework.
- Ferrers relation/digraph excluded after [arXiv:2612.03388](https://arxiv.org/abs/2612.03388) Lean-checked Ferrers lemmas.
- Weakly semicommutative ring excluded because Batch17 LeftNilZeroSemicommutativeRing explicitly proves weak semicommutativity.

Related, distinguished:
- Existing generalized weakly symmetric ring assumes zero (not arbitrary nilpotent) triple product. Earlier nil-reversible and left-nil-zero semicommutative are different laws; WeakSymmetric includes arbitrary nilpotent premise. Source §4 cites equivalence to nil-semicommutative, searched alias.
- Centrally essential and central reversible both imply central idempotents, but different non-equivalent source hypotheses and distinct additional results.
- Ordinary Bhaskar Rao designs (c=0) and BIBD known, OpenReview surfaced combinatorial design constraints; this source is the nonzero constant-inner-product generalization, concrete c=1, parity λ−c and magnitude for all integer c.
- Related 2026 fold-factorization papers include two-block SEDF as a source concept but no Lean proof found there; the search result that mentions Lean merges neighboring abstracts. General SEDF has m arbitrary, source Prop2.3. 2026 Lean tilings paper cites SEDF work but addresses tiling pair difference statistics, not this exact condition.
- Signed total Roman domination has labels −1/1/2 with extra neighbor requirement, not this ±1 property. Search found ordinary literature and AFTD landing page unrelated, no exact formal declaration.

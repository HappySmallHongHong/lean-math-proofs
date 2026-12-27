# Batch17 specialized axiom-system studies — 12 main candidates

These independently written modules state specialized source-defined assumptions in structures and hypotheses, establish verified mathematical consequences and supply checked realizability witnesses. The restricted scope of each result is explicit; no claim of proving the axioms in isolation, new general source theorem, or first-ever Lean formalization.

| Module | Primary source and scope | Main verified consequence and model |
|---|---|---|
| TverskyAdditiveContrast | Tversky, [Features of Similarity](https://worthylab.org/wp-content/uploads/2021/08/tversky1977_featuresofsimilarity_psychreview.pdf#page=19), Psychological Review84 (1977), pp332,345–347. Finite features, nonnegative additive feature-measure, unnormalized asymmetric numerical contrast with weights θ,α,β≥0; explicitly the source's additive specialization, not its qualitative solvability/independence characterization. | `splitMeasure`, `scoreFormula`, `asymmetry`, `symmetricIff` give exact symmetry condition for arbitrary features, `equalProminenceRank` reduces equal-prominence comparisons to intersection measures. Cardinal model has scores 0 and −1 in opposite directions. Not Tversky's already formalized symmetric ratio/Jaccard variant. |
| YaariDualUtility | Yaari, [The Dual Theory of Choice under Risk](https://www.kreienbuhl-mc.com/wp-content/uploads/2015/12/Yaari_1987-Dual-Theorie-of-Risk.pdf), Econometrica55 (1987) 95–115, dual payment-mixing independence and numerical representation. Fixed two quantile cells, ordered normalized payments in [0,1]; normalized numerical utility affine on payment mixtures (as opposed to probability mixtures). | `weightBounds`, `representation` recover exact one-weight utility representation on this entire cell; `equivalent` certainty equivalent between payoffs; model for every weight in [0,1], example weight1/4. No unrestricted dual preference representation theorem claimed. |
| RaschSpecificObjectivity | Rasch’s own [Specific Objectivity](https://www.rasch.org/memo18.htm) and Linacre’s [Dichotomous Rasch Model derived from Specific Objectivity](https://rasch.org/rmt/rmt11a.htm). Arbitrary persons/items, positive dichotomous response odds, person comparison independent of item. | `factored` exact multiplicative person/item factorization, `itemObjective` converse comparison, `uniqueScaling` unique factors up to common inverse scale, `pairPatternRatio` cancels person ability in ratio of equal-total, conditionally independent response patterns. Concrete Bool persons/items probabilities 6/7 and 1/2. Not the previous positive contingency table scaling invariant (statistical response odds and specific-objectivity structure here). |
| KeeneyMutualUtilityIndependence | Keeney, [Multiplicative Utility Functions](https://doi.org/10.1287/opre.22.1.22), Operations Research22 (1974); [Keeney's IIASA exposition](https://pure.iiasa.ac.at/id/eprint/440/1/RM-75-076.pdf#page=14) on conditional utilities related by positive affine transformations. Two attributes normalized [0,1], nondegenerate increasing endpoints and full conditional affine relations, mathematical utility functions rather than the preference foundations. | `representation` exact multilinear formula, `rectangleInteraction`, `additiveIff` additive case iff sum of endpoint weights equals1. Model (x+y+xy)/3 disproves additive independence. |
| DesterckeBurgerBinaryConflict | Destercke–Burger, [Toward an Axiomatic Definition of Conflict Between Belief Functions](https://www.researchgate.net/publication/230826044_Toward_an_Axiomatic_Definition_of_Conflict_Between_Belief_Functions), IEEE Trans Cybern43 (2013), DOI10.1109/TSMCB.2012.2212703, Properties3–7. Binary frame normalized mass on two singletons and union, independent sources weak consistency, imprecision reduces singleton mass, refinement restricted to relabeling within fixed frame. | `crossRange`, `zeroCharacter`, `oneCharacter` exact extremes; bilinear independent-source conflict model; `selfConflict` proves any measure satisfying zero axiom has positive self-conflict on fair distribution, hence cannot be a metric. Concrete model score1/2. Distinct from prior DempsterMassFunction only modeling mass estimates. |
| DeeganPackelPowerIndex | Deegan–Packel 1978, [A new index of power for simple n-person games](https://doi.org/10.1007/BF01753239), axioms EFF, NP, SYM, DPM as restated in [Mergeable weighted majority games and characterizations of some power indices](https://link.springer.com/article/10.1007/s10479-023-05340-3), §2. Arbitrary finite players, game represented by nonempty antichain of nonempty minimum winning coalitions; equal membership symmetry and disjoint compatible coalition merger. | `singletonFormula`, `unique` prove full formula from four axioms, `sumSummand`, `model` prove all axioms for that formula; two coalition sample on three players gives (1/2,1/4,1/4) (first two computed explicitly). Not ordinal Banzhaf or Shapley. |
| KalaiProportionalBargaining | Kalai 1977; Carvalho [Proportional Bargaining Solutions, Strictly Comprehensive Sets and the Axiom of Continuity](https://repositorio.iscte-iul.pt/server/api/core/bitstreams/512bae81-1e70-4fce-adcb-fe1f90416105/content#page=4), axioms 1,2,4,6a and positivity. Two agents, normalized disagreement and downward comprehensive nonnegative sets with positive point/max on every positive ray (compactness consequence in source). Strong monotonicity implies individual monotonicity. | `rayPositive`, `rayMonotone`, `rayIIA`, `rayHomogeneous`, `model` prove chosen ray rule satisfies feasibility, strong rationality, weak Pareto, homogeneity, strong monotonicity, independence of irrelevant alternatives; triangle admits rays and concrete budget6, ray(1,2) gives (2,4). No claim of all-rules representation or source continuity theorem. |
| SkaperdasContestSuccess | Skaperdas, [Contest Success Functions](https://sites.socsci.uci.edu/~sskaperd/skaperdasET1996.pdf), Economic Theory7 (1996), pp283–290, probabilistic normalization, anonymity/fairness, monotonicity, IIA and common-scale homogeneity. Positive efforts, binary and ordered triple contests, IIA via pairwise odds; needed reflexive fairness and ratio monotonicity expressed directly. | `cocycle`, `ratio`, `multiplicative`, `powerLaw`: common scaling plus triple IIA imply multiplicative binary odds, exact odds law on integer powers, no general power-law exponent characterization. Ratio-form model, example efforts2,3,5. Prior Luce choice lacks effort multiplication/scaling. |
| MokkenMonotoneHomogeneity | Mokken 1971, as presented by van Schuur [Mokken Scaling](https://pure.rug.nl/ws/portalfiles/portal/32065541/SchuurWHvan-Mokken-RUG-2003.pdf#page=8), §3; [Psychometrika 2008 paper](https://link.springer.com/content/pdf/10.1007/s11336-007-9034-z.pdf#page=6) restates assumptions and nonnegative covariance result. Two ordered latent classes, arbitrary item set, strictly interior item response probabilities monotone by ability and conditional independent response products. | `covariance`, `nonnegativeCovariance`, `strictCovariance` exact decomposition for distinct items. `notRaschPossible` explicit monotone homogeneous example has positive covariance and violates Rasch's person odds-ratio invariance, so not a rephrasing of Rasch. |
| TverskyEliminationByAspects | Tversky, [Elimination by Aspects: A Theory of Choice](https://doi.org/10.1037/h0032955) (1972), [author collected reprint pp469 onward](https://cseweb.ucsd.edu/~gary/PAPER-SUGGESTIONS/Preference%2C%20Belief%2C%20and%20Similarity%20Selected%20Writings%20%28Bradford%20Books%29.pdf#page=486). Three alternatives with individual positive features and one aspect unique to A/B pair, choice by recursive probabilistic elimination, numeric model of all pair/triple menus, not the full behavioral characterization. | `unique`, `normalized`, `sharedAspectEffect` strict failure of Luce IIA from shared aspect. Concrete unit weights yields P_A=3/8, P_C=1/4, binary P_A against C=2/3. Distinct from additive contrast similarity and random consideration; EBA aspect selection removes options rather than selecting each independently. |
| CCRProductionTechnology | Banker–Charnes–Cooper, [Some Models for Estimating Technical and Scale Inefficiencies in Data Envelopment Analysis](https://file.lianxh.cn/Refs/TE/Zhang/Banker_1984_MS.pdf#page=5), Management Science30 (1984), CCR production possibility set postulates. One input and one output, two observed points with positive input and nonnegative output; convexity, free disposal, constant returns, minimal extrapolation via intersection of all admissible containing technologies. | `rayUnion`, `frontier`, `frontierContains`, `characterization` prove exact minimal feasibility under max observed productivity slope. `inputEfficiency` identifies radial input threshold. Concrete points (1,2),(2,3) imply output4 possible at input2 but output5 impossible. |
| ChewWeightedUtility | Chew–MacCrimmon 1979 and Chew [A Generalization of the Quasilinear Mean...](https://www.researchgate.net/publication/4814841_A_Generalization_of_the_Quasilinear_Mean_with_Applications_to_the_Measurement_of_Income_Inequality_and_Decision_Theory_Resolving_the_Allais_Paradox) (1983), Chew–Epstein (1989) DOI10.1016/0022-0531(89)90079-3; numerical representation in [Chew–Tan, The Market for Sweepstakes](https://doi.org/10.1111/0034-6527.00359) and [Stanford Encyclopedia Eq2](https://plato.stanford.edu/entries/decision-theory-descriptive/). Three-outcome lottery, positive consequence-specific weights and real utilities, weighted numerator divided by expected weight. Numeric class, not source preference axiom representation characterization. | `denPositive`, `denAffine`, `numAffine`, `between` strict betweenness of two unequal lotteries, `indifferentMix` equal-score mixture invariance, `independenceFails` explicit common-mixture independence violation for unequal weights. Not Fishburn skew-symmetric bilinear utility (which may be intransitive). |

Strict checks: Lean4.19.0 and pinned mathlib. Every file evaluated with `lake env lean -DwarningAsError=true ABS_FILE` until exact final source EXIT=0. Standard dependency audits in .log files; no sorry/admit/native_decide or globally asserted custom axioms. SHA lock in SHA256SUMS.txt.

# Public prior-art assessment

Screened 2026-12-26 UTC against prior 922-module repository, canonical pinned mathlib and full 140214-record Workbook/Plus, compfiles, ProofNet and miniF2F. Public web name/alias/source searches with Lean formalization, GitHub, Pith, CSLib/CSLibFrontier, formal papers, Prove2Me, ATLAS/Trough and independent reviewer. Bounded public discoverability only, not a proof of all-world novelty or exhaustive code search.

| Candidate | Exact / alias queries | Match disposition |
|---|---|---|
| TverskyAdditiveContrast | "Tversky" "contrast model" Lean theorem formalization github, additive feature similarity | Already formalized *symmetric ratio* variant in [Jaccard blueprint](https://bjoernkjoshanssen.github.io/jaccard/blueprint/index.html), arXiv2111.02498. Different from arbitrary additive feature measure, asymmetric unnormalized contrast and exact asymmetry/comparison consequences here. Not the ratio model. |
| YaariDualUtility | "Yaari" "dual theory" Lean formalization github; dual utility | Mathematical economics and dual utility sources, no exact public Lean in searched results. |
| RaschSpecificObjectivity | "Rasch model" "Lean" theorem formalization github Pith, specific objectivity, dichotomous items | No exact public Lean found. Earlier Edwards odds association for contingency tables not specific person/item response probabilities or equal-total response cancellation. |
| KeeneyMutualUtilityIndependence | "utility independence" Keeney Lean formalization github; Pith Keeney "utility independence" | Primary literature and applications, no exact. |
| DesterckeBurgerBinaryConflict | "belief function" "conflict measure" Lean formalization github; Destercke Burger, imprecision monotonicity | Existing prior mass function framework separate from conflict axioms/metric exclusion; no exact. |
| DeeganPackelPowerIndex | "Deegan" "Packel" Lean formalization theorem github; weighted/minimal winning coalition axioms | Prior ordinal Banzhaf and other power indices not equal DP model. Source and software R references only in targeted search. |
| KalaiProportionalBargaining | "Kalai" "proportional" bargaining axioms Lean formalization github; Kalai "bargaining" Lean Pith | Kalai/S-families of bargaining papers, Raiffa CLI unrelated. No exact eligible framework found. |
| SkaperdasContestSuccess | "contest success function" Skaperdas "Lean" formalization github Tullock, "Tullock" "Lean" contest formal proof github, Prove2Me | Primary CSF articles, no exact. Prior Luce axiom does not cover homogeneity in scaled real efforts or multiplicative odds. |
| MokkenMonotoneHomogeneity | "Mokken" "Lean" formalization theorem github Pith; monotone homogeneity | R Mokken scale packages and journal papers, no exact Lean. Model itself witnesses non-equivalence to Rasch. |
| TverskyEliminationByAspects | "elimination by aspects" Tversky Lean theorem formalization github; CSLib/choice by elimination | Stochastic model literature, no precise Lean implementation found. Unlike Luce and random consideration. |
| CCRProductionTechnology | "data envelopment analysis" "Lean" formalization github Pith CCR; "production possibility" Lean | GitHub hits contain lean healthcare/manufacturing or author Yu Lean, not Lean code. No exact. |
| ChewWeightedUtility | "weighted utility" Chew "Lean" formalization github theorem, positive weights ratio, weighted expected utility | Nonexpected utility research and standard decision models computationally unrelated, no exact. |

Additional exact public site scans for keywords using Pith, CSLib, Trough, ATLAS, Prove2Me and source titles, and local results in LOCAL_SCREEN. Generic mathematical primitives (weighted averages, convexity, finite sums, cardinalities, odds) are already in libraries; this does not mean each named axiom framework is present. Closely related known frameworks were not counted as identical without exact statement/coverage evidence.

# Screened but not counted

- **Williams–Beer partial information decomposition**: exact prior formalization [pid-lean revision 36fb894 in dit documentation](https://docs.dit.io/en/latest/measures/pid.html), and [LeftToSolve formalized PID tangle question](https://lefttosolve.com/p/mo-252397). Excluded before writing.
- **Kemeny–Snell strong lumpability**: already excluded in Batch16, public LemmaLib Lean [UAC-022](https://github.com/ilakkmanoharan/lemmalib/blob/main/reasoningtraces/universe-as-computation/UAC-022.md).
- **Quesada Egghe axiom characterization**: mathematical inconsistency detected in author manuscript, not a realizable axiom system and thus not counted. Separate Errata companion gives a finite counterexample and derives contradiction from precise restricted printed axioms. Source inspection of author manuscript, not assertion of verified publisher final version.
- **Tversky ratio model** symmetric normalized Jaccard family: exact related public Lean [Jaccard blueprint](https://bjoernkjoshanssen.github.io/jaccard/blueprint/index.html). Only source's distinct asymmetric additive *contrast* model chosen.

## Additional algebra frameworks
# Batch17, four sourced specialized ring axiomatic frameworks, locked

All four verified actual strict Lean4.19.0 with pinned mathlib c44e0c8ee63ca166450922a373c7409c5d26b00b from lean-math-proofs-batch17 via `lake env lean -DwarningAsError=true ABS_FILE`, each EXIT=0. All audits standard axioms only. Previous two reserve files were **uncounted** in Batch16 and freshly reverified unchanged SHA; new other two distinct full source law predicates, consequences and concrete models.

| Name | Primary source and exact law scope | Substantial result and concrete model |
|---|---|---|
| RegularFusibleRing | Koşan–Matczuk, *On Fusible Rings*, [arXiv:1901.00152 primary manuscript](https://arxiv.org/pdf/1901.00152#page=4), Def2.1 p2 and Lemma2.11 p4. Explicit commutative specialization of regular left fusibility: every nonzero a has regular s and sa=c+w with zero-divisor c, regular w. | Reducedness (all nilpotents zero) using annihilator of c and induction; domain model and actual non-domain Q×Q with zero-divisor witnesses; ZMod4 excluded. |
| WeaklyTwoInvolutionCleanRing | Hassan, *On Weakly 2-Invo Clean Rings With Some Properties in Graph Theory*, [DOI10.1155/ijmm/3682352](https://onlinelibrary.wiley.com/doi/10.1155/ijmm/3682352), Sec2 Def1. Every element ±idempotent + two involutions, each squaring to 1. | In integral domain all elements lie in {-3,-2,-1,0,1,2,3}; concrete ZMod7 satisfies full law, ZMod11 fails on4. |
| LeftNilZeroSemicommutativeRing | Sanjiv Subba–Tikaram Subedi, *Left Nil Zero Semicommutative rings*, [publisher article 62926](https://www.periodicos.uem.br/ojs/index.php/BSocParanMat/article/view/62926); [primary manuscript arXiv:2112.11697](https://arxiv.org/pdf/2112.11697#page=2), Def2.1 p2 and Cor2.5 p3. All left annihilators of nilpotents two-sided ideals, encoded equivalently by x·a=0 ⇒ x·r·a=0 for nilpotent a; left-ideal conditions already automatic. | Strong explicit square-zero weak semicommutativity (a·b=0 ⇒ (a·r·b)^2=0), hence Cor2.5; commutative rings provide models, ZMod4 with nonzero nilpotent2 concrete. |
| UniquelyCleanRing | W.K. Nicholson–Y. Zhou, *Rings in which elements are uniquely the sum of an idempotent and a unit*, Glasgow Math J 46(2) (2004) 227–236, [DOI10.1017/S0017089504001727](https://doi.org/10.1017/S0017089504001727), Definition pp227–228, Lemma4 and Cor5 p228. Every element has exactly one idempotent e such that a−e unit (equivalent uniqueness of decomposition, since unit fixed by e). | Centrality of every idempotent via two-sided square-zero perturbations, direct finiteness ab=1⇒ba=1, concrete ZMod2 model. |

## Public exact/strong subsumption check, 2026-12-27 Shanghai

Full 922-main baseline/current prior exclusion scan, Mathlib pinned source, miniF2F, ProofNet, CompFiles and complete canonical Workbook+Plus 140214 checked. Regex name/alias queries `regular.?fusible`, `left.?fusible`, `weakly.?two.?involution.?clean`, `weakly.?2.?invo.?clean`, `lnzs`, `left.?nil.?zero.?semicommutative`, `uniquely.?clean` all returned no relevant Lean match; canonical natural+formal additionally idempotent+unit+unique+ring and nilpotent+annihilator+ideal yielded 0. Prior reserve canonical scans retained; two exact hashes unchanged. Public web searches precise framework names and source authors with Lean/Lean4, GitHub, ATLAS/Trough, Pith, CSLibFrontier: ordinary primary mathematical papers and unrelated sources, no precise Lean definition or direct encompassing formal treatment located. Limited search, not global first claim.

Distinctions: Regular fusible is not special almost clean (idempotent and disjoint ideals), unit-additive, fine or nil-reversible. Weakly two-involution-clean requires two involutions rather than one, nilpotent, arbitrary unit or tripotent. Left nil zero semicommutative is weaker than full semicommutativity and distinct from nil reversible, GWS, star-reversible; source T2 example distinguishes it, and derived explicit square-zero implication does not simply restate a prior law. Uniquely clean requires unique idempotent+unit decomposition, not nil-clean or arbitrary clean existence, and other prior clean-type frameworks do not establish that uniqueness. None are counted name rebrands of prior modules. No publication of primary manuscript copies.

## Additional combinatorial and geometric frameworks
# Batch17 four source-defined mathematics frameworks

## BangJensenLocallySemicomplete
Primary source: J. Bang-Jensen, "Locally semicomplete digraphs: A generalization of tournaments", J. Graph Theory 14(3), 371–390 (1990), [DOI](https://doi.org/10.1002/jgt.3190140310); author institutional record https://portal.findresearcher.sdu.dk/en/publications/locally-semicomplete-digraphs-a-generalization-of-tournaments/. Both in- and out-neighborhoods induce semicomplete digraphs (either direction for distinct pair), loopless relation. The general proof shows every triple of distinct neighbors of a vertex has an adjacent pair (underlying claw-free), converse digraph closure. Fin4 directed cycle satisfies local condition but isn't semicomplete or quasi-transitive, demonstrating genuine distinction from Batch16 quasi-transitive digraphs. The general statements apply to arbitrary carrier and in particular finite digraphs.

## DirectedTripleSystem
Primary source: [Smallest defining sets of directed triple systems](https://www.sciencedirect.com/science/article/pii/S0012365X08004159), opening definition. Finite nonempty carrier, collection of ordered distinct triples, with each ordered distinct pair contained as a subsequence in exactly one. Three covered edges are a→b,a→c,b→c, importantly NOT cyclic Mendelsohn edges. Proves distinct triples cover opposite directed versions of every unordered pair, and they are exactly the two triples covering it when order of the pair is ignored. Concrete 3-point model using (0,1,2),(2,1,0). Equivalent to underlying multiset 2-(v,3,2) incidence property; no claim that directed triples are Mendelsohn triples.

## BalancedTernaryDesign
Primary source: author exposition, Thomas Kunkle and Dinesh Sarvate, [Balanced (Part) Ternary Designs, §1.1](https://kunklet.people.charleston.edu/section.pdf), revision 25 Sept 1996. Finite indexed multiset blocks whose entries are 0,1,2; block size K≤V, constant replication R, precise single/double multiplicity counts ρ1/ρ2 and R=ρ1+2ρ2, distinct-pair products summed to λ. General double-counting proves VR=BK and Gram row-sum equation Σ_b M_pb²+(V−1)λ=RK. Non-binary model points Fin3, blocks Fin6, all ordered distinct pairs of points (x,y) realized by multisets {x,x,y}; exact BTD(3,6;2,2,6;3,4) verified.

## PrazmowskiSemiform
Primary source: K. Prażmowski and M. Żynel, [Affine semipolar spaces](https://doi.org/10.1007/s00022-019-0494-y), J. Geometry 110:37 (2019), [arXiv v1](https://arxiv.org/abs/1203.2662), PDF Definition 2.1, C1–C3, Lemma 2.6 and Lemma 2.15. Commutative field characteristic ≠2, vector spaces V,W, alternating bilinear η and translation-invariant, scalar-homogeneous, cocycle atlas δ. Semiform ρ((v,u),(v',u'))=η(u,u')−δ(v,v'). Exact affine atlas representation as linear map on difference derived, including linearity of constructed map. Proves zero semiform relation between p and p+q implies every pair of points p+aq,p+bq has zero semiform (line-collinearity). No extra nondegeneracy assumption needed for this implication. Rational vector model η determinant on ℚ² and ordinary difference atlas on ℚ, nontrivial value1 and nonzero value with zero second argument (not bilinear as ρ).

# Bounded novelty screen

Full fixed local corpora scan: Workbook/Plus 140214 records; miniF2F 492 Lean; ProofNet 131 Lean and 99884 JSONL; Compfiles 683 Lean; pinned Mathlib 6305 Lean; baseline 922 Lean. Screen exact names, alternate separators, known aliases and source author transliteration via screen.py; all four zero hits in novelty_scan_raw.txt. Baseline and earlier source selections also checked. The public indexed search targeted Lean, Lean4, Mathlib, GitHub, Pith, ATLAS/Trough, CSLibFrontier, LeftToSolve, trureturing, ETP, and relevant aliases; no exact statement/proof or direct coverage found. This does not establish worldwide novelty.

## Deliberately checked related results
- Locally semicomplete: https://lefttosolve.com/p/arxiv-2504.21628 contains an explicit different Lean statement concerning degree restrictions for nonadjacent pairs under a Bang-Jensen–Gutin–Li condition; it does not define the local in/out semicomplete axioms or prove claw-freeness/reversal. https://pith.science/paper/2607.17150 discusses this as ordinary background, not precise Lean code. Historical Batch16 BangJensenQuasiTransitiveDigraph concerns directed two-paths, distinct from shared-neighbor condition; proper cycle model separates them.
- Directed triple system: source is the transitive triple ordered-pair decomposition; public cyclic Mendelsohn triple definitions and historical Bennett module differ in the third edge, and are not direct coverage of the exact transitive system. No exact indexed Lean definition located.
- Balanced ternary design: https://github.com/bonninr/awesome-ai-solved-math/blob/main/entries/balanced-ternary-designs.md reports concrete nonexistence of three BTD instances with DRAT/CP-SAT, explicitly not Lean. WikiLean https://wikilean.jackmccarthy.org/Combinatorial_design.html reproduces encyclopedia prose and illustrations, not a Lean statement or proof. No exact Lean matrix axioms or parameters proof located.
- Semiform: queries "semiform" Lean Prażmowski, "affine atlas" semiform Lean, "affine semipolar spaces" Lean mathlib and aliases; found primary mathematical article but no precise public Lean formalization. Generic linear/alternating maps don't themselves encode this affine cocycle framework.

## Exclusions before selection
- Hall triple system: exact formal IsHall and theorem PP12Geom.isHall on https://www.mefyi.com/papers/projective-plane-12-subplanes/, excluded.
- Rectangular design: conservative exclusion due related rectangular construction publicly stated in Lean https://lefttosolve.com/p/amarra-devillers-praeger-conjecture-5-6. No claim these mathematical definitions are identical.
- Veldkamp space: background indexed result and possible formalization leads; not included.

## Prior-art screening for the 12 preference, measurement and decision frameworks
# Local public-corpus and prior-batch screen

Pre-integration exact 922-module baseline (Batch17 staging excluded). Pinned mathlib source and corpus versions shared by root. Bounded regex/name/alias screen, not a proof of absence.

Workbook + Plus entries 140214, SHA256 `577430f83caf094f1d9b99c9a3d18d92130fa21e74939d1b528b39c1927a7b0c`.

## TverskyAdditiveContrast

`Tversky|contrast.?model|additive.?feature`

- baseline: 0 matching lines.
- mathlib: 0 matching lines.
- compfiles: 0 matching lines.
- proofnet: 0 matching lines.
- minif2f: 0 matching lines.
- Workbook/Plus: 0 matching entries; indices [].

## YaariDualUtility

`Yaari|dual.?utility|dual.?theory.*risk`

- baseline: 0 matching lines.
- mathlib: 0 matching lines.
- compfiles: 0 matching lines.
- proofnet: 0 matching lines.
- minif2f: 0 matching lines.
- Workbook/Plus: 0 matching entries; indices [].

## RaschSpecificObjectivity

`Rasch|specific.?objectivity|dichotomous.?item`

- baseline: 0 matching lines.
- mathlib: 0 matching lines.
- compfiles: 0 matching lines.
- proofnet: 0 matching lines.
- minif2f: 0 matching lines.
- Workbook/Plus: 0 matching entries; indices [].

## KeeneyMutualUtilityIndependence

`Keeney|Raiffa|mutual.?utility.?independence|multi.?attribute.?utility`

- baseline: 0 matching lines.
- mathlib: 0 matching lines.
- compfiles: 0 matching lines.
- proofnet: 0 matching lines.
- minif2f: 0 matching lines.
- Workbook/Plus: 0 matching entries; indices [].

## DesterckeBurgerBinaryConflict

`Destercke|Burger.*conflict|belief.?conflict|imprecision.?monotonicity`

- baseline: 0 matching lines.
- mathlib: 0 matching lines.
- compfiles: 0 matching lines.
- proofnet: 0 matching lines.
- minif2f: 0 matching lines.
- Workbook/Plus: 0 matching entries; indices [].

## DeeganPackelPowerIndex

`Deegan|Packel|power.?index|minimum.?winning.?coalition|minimal.?winning.?coalition`

- baseline: 0 matching lines.
- mathlib: 0 matching lines.
- compfiles: 0 matching lines.
- proofnet: 0 matching lines.
- minif2f: 0 matching lines.
- Workbook/Plus: 0 matching entries; indices [].

## KalaiProportionalBargaining

`Kalai|proportional.?bargaining|bargaining.?solution`

- baseline: 0 matching lines.
- mathlib: 0 matching lines.
- compfiles: 0 matching lines.
- proofnet: 0 matching lines.
- minif2f: 0 matching lines.
- Workbook/Plus: 0 matching entries; indices [].

## SkaperdasContestSuccess

`Skaperdas|Tullock|contest.?success.?function`

- baseline: 0 matching lines.
- mathlib: 0 matching lines.
- compfiles: 0 matching lines.
- proofnet: 0 matching lines.
- minif2f: 0 matching lines.
- Workbook/Plus: 0 matching entries; indices [].

## MokkenMonotoneHomogeneity

`Mokken|monotone.?homogeneity|local.?independence`

- baseline: 0 matching lines.
- mathlib: 0 matching lines.
- compfiles: 0 matching lines.
- proofnet: 0 matching lines.
- minif2f: 0 matching lines.
- Workbook/Plus: 0 matching entries; indices [].

## TverskyEliminationByAspects

`elimination.?by.?aspects|choice.?by.?elimination|Tversky`

- baseline: 0 matching lines.
- mathlib: 0 matching lines.
- compfiles: 0 matching lines.
- proofnet: 0 matching lines.
- minif2f: 0 matching lines.
- Workbook/Plus: 0 matching entries; indices [].

## CCRProductionTechnology

`Charnes|Cooper.*Rhodes|data.?envelopment|production.?possibility|free.?disposability`

- baseline: 0 matching lines.
- mathlib: 0 matching lines.
- compfiles: 0 matching lines.
- proofnet: 0 matching lines.
- minif2f: 0 matching lines.
- Workbook/Plus: 0 matching entries; indices [].

## ChewWeightedUtility

`Chew.?MacCrimmon|Chew.*utility|weighted.?expected.?utility|weighted.?utility`

- baseline: 0 matching lines.
- mathlib: 0 matching lines.
- compfiles: 0 matching lines.
- proofnet: 0 matching lines.
- minif2f: 0 matching lines.
- Workbook/Plus: 0 matching entries; indices [].

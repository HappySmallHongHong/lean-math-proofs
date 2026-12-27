# Batch 21 — sourced mathematical model and axiomatic studies

The final 20 modules are independent local hypotheses, not claims that a mathematical axiom is itself a theorem. Ordinary Mathlib types/reals/finite sets are used. Each uses explicit structural data/conditions and derives an exact consequence and concrete nondegenerate model. Several examples are intentionally finite specializations of a source's wider framework; none claims the general source theorem in full.

| Module | Primary publication and exact scope | Checked mathematical target |
|---|---|---|
| WeightedSurplusDivision | [The Weighted Surplus Division Value for Cooperative Games, Symmetry 11 (2019) 1169](https://www.mdpi.com/2073-8994/11/9/1169), equal disweighted complaint result in optimization section; two players, stand-alone and grand-coalition values, positive weights summing to one. | Efficiency plus equal weight-adjusted complaint iff each receives stand-alone payoff plus weight times surplus; unique solution; model 3,6. |
| LeinsterCobboldDiversity | [Leinster & Cobbold, Measuring diversity: the importance of species similarity, Ecology 93 (2012), 477–489](https://www.pure.ed.ac.uk/ws/files/16566744/Measuring_diversity_the_importance_of_species_similarity.pdf#page=5), order q=2 similarity-aware diversity, two species and symmetric unit-diagonal Z. | Strictly positive concentration; balanced proportions maximize diversity and uniquely do so if cross similarity <1; strict example. Not prior effective number with no similarity matrix. |
| OgryczakMeanSemideviation | [Ogryczak & Ruszczyński, From stochastic dominance to mean-risk models: Semideviations as risk measures, EJOR 116 (1999) 33–50](https://doi.org/10.1016/S0377-2217(98)00167-2), [author PDF](https://www.ia.pw.edu.pl/~wogrycza/publikacje/artykuly/myejor99.pdf#page=2), absolute lower central semideviation; equally likely two outcomes. | Exact semideviation (high-low)/4 and sharp k≤2 criterion for monotonicity of mean−k*semideviation under both ordered outcomes increasing, k≥0. Not general stochastic dominance characterization. |
| VariablePrecisionRoughSets | [Ziarko, Variable precision rough set model, JCSS 46 (1993) 39–59](https://doi.org/10.1016/0022-0000(93)90048-2), exact restatement [2014 Variable Precision Covering-Based Rough Set Model, Def.8](https://pmc.ncbi.nlm.nih.gov/articles/PMC4142164/), equivalence granules, error percentage beta∈[0,1/2). | Lower⊆upper, increasing beta expands lower and contracts upper; lower need not lie in the original target (one three-object granule, two also in target). Unlike earlier exact covering-rough approximation and abstract rough inclusion function. |
| ElectreVetoOutranking | Roy ELECTRE I, exact concordance/no-veto conditions in [Greco et al., Fifty years of multiple criteria decision analysis, EJOR](https://www.sciencedirect.com/science/article/pii/S0377221724005988), ELECTRE section no-veto equation (2); three equal-weight criteria, threshold 2/3, constant integer veto. | Pareto dominance implies outranking; actual 3-cycle proves nontransitive; tightening veto reverses a concordance-passing result. |
| HoskingBinaryLMoments | [Hosking, L-Moments: Analysis and Estimation of Distributions Using Linear Combinations of Order Statistics, JRSS B 52 (1990) 105–124](https://doi.org/10.1111/j.2517-6161.1990.tb01775.x), [author article section 2.4](https://www.researchgate.net/profile/Mohamed_Renima/post/L-moment-method-use/attachment/5fa5a824828e0b000160e868/AS%3A954961634553856%401604692004025/download/Lmoment.pdf#page=7), L2 and L3 via expected order statistics; iid Bernoulli with p strictly between zero and one. | Explicit L2=p(1−p), L3=p(1−p)(1−2p), skew ratio 1−2p strictly in (−1,1), model p=1/4. |
| JohnstonPowerIndex | [Characterizations of the Deegan–Packel and Johnston power indices, EJOR (2007)](https://www.sciencedirect.com/science/article/pii/S0377221705009057), vulnerable coalition critical members share unit equally, normalized across vulnerable coalitions; also [Aggregated Power Indices, Entropy 25 (2023) 429, definition section](https://www.mdpi.com/1099-4300/25/3/429). | Arbitrary finite nonempty critical-set family: per-coalition shares sum to 1 and normalized total power is 1. Three-player weighted veto model critical sets {0,1},{0,2},{0}, powers 2/3,1/6,1/6. Unlike Deegan–Packel, also nonminimal vulnerable coalitions. |
| AlkireFosterAdjustedHeadcount | [Alkire & Foster, Counting and multidimensional poverty measurement, J Public Econ 95 (2011) 476–487](https://doi.org/10.1016/j.jpubeco.2010.11.006); [Oxford author manuscript, dual cutoffs p.9](https://ora.ox.ac.uk/objects/uuid%3A410bf696-61c2-4d0a-919d-8d8b8968efb6/files/m3c68bc4f0245227669fb8e7c24c5744b#page=9); equal dimension weights M0 after first dimension-specific deprivation cut. | Count censors nonpoor at k; adjusted headcount monotone under expansion of every individual's deprivation set. Finite sample with k=2 verifies censored count 2. Prior unidimensional PovertyMeasure differs. |
| DINACognitiveDiagnosis | [von Davier, The Log-Linear Cognitive Diagnostic Model as a Special Case of the General Diagnostic Model, ETS (2014)](https://doi.org/10.1002/ets2.12043), DINA subsection: conjunction of all required skills, success 1−slip if satisfied, guess if not. Strict informative condition g+s<1. | Mastery inclusion monotonicity, strict improvement iff moving from missing a required skill to satisfying all. Model with two required skills demonstrates either alone is insufficient. Distinct multidimensional conjunction, not previous unidimensional Rasch/Mokken. |
| FehrSchmidtInequityAversion | [Fehr & Schmidt, A Theory of Fairness, Competition, and Cooperation, QJE 114 (1999) 817–868, Eq.1 and bilateral ultimatum calculation p.829](https://econweb.ucsd.edu/~jandreon/Econ264/papers/Fehr%20Schmidt%20QJE%201999.pdf#page=13); bilateral utility own monetary payoff minus alpha disadvantaged and beta advantaged inequality penalties, 0≤beta≤alpha and beta<1. | Exact low-offer acceptance threshold alpha/(1+2alpha); proposer utility strictly increases with offered share below half iff beta>1/2. Concrete rejection. |
| SelfConfirmingSequentialGame | [Fudenberg & Levine, Self-Confirming Equilibrium, Econometrica 61 (1993) 523–545](https://economics.mit.edu/sites/default/files/inline-files/sce.pdf#page=2), best response to beliefs correct along realized path; pure deterministic enter/stay game, player 2 sees action only after entry. | Nash implies self-confirming; if entry occurs then belief must equal actual move, giving Nash; off-path incorrect beliefs give strict counterexample to reverse implication. Restricted pure model, not the general mixed-strategy equilibrium theorem. |
| MantelHaenszelPooling | Mantel & Haenszel 1959, [The Mantel-Haenszel Procedure Revisited, PLOS ONE 8 (2013) e58327, Eq.(1)](https://pmc.ncbi.nlm.nih.gov/articles/PMC3596394/pdf/#page=2); two positive contingency tables. | Common stratum odds ratio exactly recovered; pooled estimator lies between stratum ratios; unequal model gives strict inequalities. Earlier Edwards odds association is a single-table measure. |
| CronbachTwoItemAlpha | [Cronbach, Coefficient Alpha and the Internal Structure of Tests, Psychometrika 16 (1951), 297–334, Eq. (2)](https://cda.psych.uiuc.edu/psychometrika_highly_cited_articles/cronbach_1951.pdf#page=3), two-item covariance matrix with PSD determinant and positive total variance. | Equivalent expression 4c/(v1+v2+2c), alpha≤1, negative iff covariance negative, valid covariance model alpha=−2. Not claim alpha always estimates actual reliability. |
| DingVanderWeeleBoundingFactor | [Ding & VanderWeele, Sensitivity Analysis Without Assumptions, Epidemiology 27 (2016) 368–377](https://pmc.ncbi.nlm.nih.gov/articles/PMC4820664/) and [author preprint](https://arxiv.org/abs/1507.03984), joint bounding-factor formula for sensitivity parameters x,y≥1. | Factor between 1 and each parameter, strictly improves minimum if both >1; exact model x=2,y=3 factor 3/2. Algebraic properties only; not source's full confounding identification theorem, not individual health guidance. |
| DorfmanPoolTesting | [Dorfman, The Detection of Defective Members of Large Populations, Ann Math Stat 14 (1943), 436–440, p.437](https://jhanley.biostat.mcgill.ca/bios601/Likelihood/Dorfman1943PooledTests.pdf#page=3), independent binary statuses and ideal tests, positive pool causes individual retesting, n≥2. | Pair saves precisely iff (1−p)^2>1/2; triple uses fewer expected tests per person than pair iff p(1−p)^2<1/6. Exact p=1/10 witness. Not medical protocol recommendations. |
| BlandAltmanAgreement | [Bland & Altman, Measuring agreement in method comparison studies, Stat Methods Med Res 8 (1999), 135–160](https://doi.org/10.1177/096228029900800204), explicit abstract estimated limits mean difference ±1.96 SD; deterministic bias/SD summaries. | Both limits lie in ±t iff |bias|+1.96 SD≤t; swapping methods leaves condition invariant; explicit tolerance-dependent witness. Not a proof of 95% stochastic coverage. |
| MalmquistProductivityDecomposition | [Färe, Grosskopf, Norris & Zhang, Productivity Growth, Technical Progress, and Efficiency Change in Industrialized Countries, AER 84 (1994) 66–83](https://file.lianxh.cn/Refs/TE/Zhang/Fare_1994_AER.pdf#page=8), Malmquist geometric mean of cross-period output distances, efficiency and technical change decomposition; four positive distances. | Actual real sqrt factorization and positive-distance witness (same technology, 4x output distance). Neither DEA estimation nor prior static CCR model. |
| RousseeuwSilhouetteWidth | [Rousseeuw, Silhouettes: a graphical aid to interpretation and validation of cluster analysis, JCAM 20 (1987), 53–65; section 2, pp.55–56](https://wis.kuleuven.be/statdatascience/robust/papers/publications-1987/rousseeuw-silhouettes-jcam-sciencedirectopenarchiv.pdf/%40%40download/file/Rousseeuw_Silhouettes_JCAM_ScienceDirectOpenArchive_1987.pdf#page=4); non-singleton point's within-cluster mean a, nearest competing-cluster mean b, max positive. | Width in [−1,1], positive iff a<b, swapped aggregates negate width, concrete positive example. Does not prove clustering algorithm or previous axiomatic CQM. |
| MoranPathAutocorrelation | [Moran, Notes on Continuous Stochastic Phenomena, Biometrika 37 (1950), 17–23](https://doi.org/10.1093/biomet/37.1-2.17), exact modern global I formula in [Spatial Regression Models for Field Trials: A Comparative Study and New Ideas, Eq.(5)](https://pmc.ncbi.nlm.nih.gov/articles/PMC9006620/). Undirected three-site path, centered nonconstant observations, sum of weights 4. | I=−(3/2)b²/(a²+b²+c²), sharp range [−1,0], witnesses [−1,2,−1] and [−1,0,1]. Not a distributional significance test. |

## Replacement source / 补位来源

| Module | Primary publication | Checked target |
|---|---|---|
| KrippendorffBinaryNominalAlpha | Klaus Krippendorff, [Computing Krippendorff’s Alpha-Reliability (2011), pp.1–3](https://www.asc.upenn.edu/sites/default/files/2021-03/Computing%20Krippendorff%27s%20Alpha-Reliability.pdf), exact binary coincidence model and author worked example. | Exact without-replacement disagreement, finite-population correction vs with-replacement Scott pi, sharp −1+2/n≤α≤1 and source worked example 2/21. |

# Replacement B21: KrippendorffBinaryNominalAlpha

Primary original author source: Klaus Krippendorff, [Computing Krippendorff's Alpha-Reliability](https://www.asc.upenn.edu/sites/default/files/2021-03/Computing%20Krippendorff%27s%20Alpha-Reliability.pdf), dated 2011-01-25, updated bibliography 2013-09-13. General formula on p.1, section A binary two complete raters p.2–3, exact symmetric weighted coincidence matrix and simplified formula on p.3, general fractional weighted coincidences p.4–5; computational formula p.7–8. Public source explicitly provides 2×2 coincidence matrix 10,4;4,2, n=20 and approximate alpha .095. The Lean exact source example computes 2/21. Nominal binary specialization of general coincidence weights, both margins positive, n>1; no global axiom, no inferential coverage claims.

Derived targets:
- observed/expected disagreement uses actual off-diagonal pairable counts and without-replacement denominator n(n−1), not independent with-replacement marginals.
- Algebraic simplification alpha=1−b(n−1)/(m0m1) for matrix [[a,b],[b,c]].
- Exact finite-population correction alpha=1−(1−pooledPi)(n−1)/n, with pooledPi the corresponding with-replacement coefficient (for two complete raters Scott's pi; see statsmodels [method documentation](https://www.statsmodels.org/dev/generated/statsmodels.stats.inter_rater.krippendorff_alpha.html)).
- Sharp lower bound −1+2/n and upper bound 1; fully disagreeing two-pair model n=4 attains −1/2, pooledPi=−1.
- Independently verified source-model alpha=2/21, matching author's rounded .095.

Prior related modules (not equivalent): B19 Warrens abstract chance correction and B20 GwetAC1 have different expected agreement. B21 CronbachTwoItemAlpha concerns covariance internal consistency and is mathematically different.


# B21 replacement prior-art screening

Excluded **EggheCitationThreshold**: independent reviewer found exact previously public historical Errata/QuesadaEggheAxiomConflict.lean, Batch17 capped Egghe g-index and exact same [4,0] witness in topCitationClaimFalse. Original B21 lock preserved but Egghe must not count/publish again. Replacement is unrelated reliability metric.

2026-12-27 public search queries:
- "Krippendorff" "alpha" "Lean4" formalization github theorem
- "Krippendorff" "alpha" Lean theorem site:pith.science OR site:trough.jackmccarthy.org OR site:github.com/google-deepmind/formal-papers
- Krippendorff 2011 computing reliability data alpha nominal coincidence expected formula pdf author

Returned author source / articles / R/Python implementations, no precise Lean binary nominal coincidence-matrix framework or exact finite-population correction. Independent light reviewer confirmed bounded public name and alias search negative. No claim of exhaustive absence; local checks search exact aliases and scope.

Actual local scan (regex krippendorff?|krippendorf|scott.{0,6}(?:pi|π)|fleiss.{0,6}kappa|without.replacement.{0,30}coinciden|coinciden.{0,30}without.replacement, case-insensitive):
- 1607 historical Lean/Markdown/CSV/text files (including all 53 historical Lean Errata, excluded .lake and .git): 0 hits.
- B21 previous 20 locked Lean sources: 0 hits.
- pinned Mathlib 6305 Lean: 0 hits.
- miniF2F 492, ProofNet 131, compfiles 683 Lean: 0 hits.
- full canonical Workbook+Plus 140214 records, SHA256 577430f83caf094f1d9b99c9a3d18d92130fa21e74939d1b528b39c1927a7b0c: 0 hits.

Actual strict Lean4.19 -DwarningAsError=true EXIT=0; six printed standard dependency sets. Independent light reviewer accepted source scope as concrete finite-sample correction rather than generic chance-correction arithmetic.


# B21 bounded public prior-art screening

Date: 2026-12-27. This is a bounded search, not a proof that no equivalent theorem exists in any formal library. Source-topic novelty means no precise matching prior Lean statement/framework was found in the searched public corpus; no claim to novelty of the underlying mathematical result. Search performed before and after writing candidates. Retained named studies are separate from prior 1162 catalog modules; several employ narrower source specializations, transparently stated in SOURCES.md.

Local screen: exact reproducible `local_screen.py` and `LOCAL_SCREEN.txt`; full normalized-name/alias scan of 1162 catalog records, 1162 historical Lean main files, 6305 Mathlib source files, 492 miniF2F, 131 ProofNet, 683 compfiles, 140214 Canonical Workbook + Plus. Workbook SHA256 577430f83caf094f1d9b99c9a3d18d92130fa21e74939d1b528b39c1927a7b0c. No substantive alias hits. Seven normalized-token-join Mathlib false hits inspected: Egghe pattern matched G/G'/he in KleinFour, Subgroup/Map, Subgroup/Order, Impartial and CommShift; lmoments matched “all moments” in Probability/Moments/IntegrableExpMul; noisyand matched prose “noisy and” in HashCommandLinter. No matching structures.

Public web searches used exact English title/name, alternate terminology and Lean/Lean4/Mathlib/theorem/formalization/GitHub with bounded site-specific queries to public GitHub, pith.science incl DeepMind Formal Papers, Trough, Prove2Me, indexed Lean community/ATLAS where results available. For risk/privacy checked MathFin and CausalSmith. Queries/results include:

- `"WeightedSurplusDivision" OR "weighted surplus division" Lean4 site:github.com OR site:pith.science OR site:trough.jackmccarthy.org`; no precise.
- `"LeinsterCobbold" OR "Leinster Cobbold" Lean theorem OR Lean4 site:pith.science OR site:github.com`; ecology software (Julia/R/Python), no Lean exact.
- `"Egghe" "g-index" Lean theorem site:pith.science OR site:github.com OR site:trough.jackmccarthy.org`; R bibliometrics only, no exact.
- `"Ogryczak" OR "semideviation" Lean theorem site:pith.science OR site:github.com OR site:formal-applied-math.github.io`; generic portfolio calculations, no precise result. MathFin corpus direct find was unavailable; no implication of full inspection.
- `"Ziarko" OR "variable precision rough sets" Lean4 Mathlib site:github.com OR site:pith.science OR site:trough.jackmccarthy.org`; no precise.
- `"ELECTRE" outranking Lean theorem site:github.com OR site:pith.science OR site:trough.jackmccarthy.org`; MCDA software, not Lean.
- `"Hosking" "L-moments" Lean theorem site:github.com OR site:pith.science OR site:trough.jackmccarthy.org`; R/Python/Fortran only.
- `"Johnston" "power index" Lean formalization site:github.com OR site:pith.science OR site:trough.jackmccarthy.org`; C++/R EPIC software, no formal Lean.
- `"Alkire Foster" "adjusted headcount" Lean theorem site:pith.science OR site:github.com OR site:trough.jackmccarthy.org`; no precise.
- `"DINA" "cognitive diagnosis" Lean theorem site:pith.science OR site:github.com OR site:trough.jackmccarthy.org`; R/Python cognitive modeling repositories, no Lean.
- `"Fehr Schmidt" inequity aversion Lean theorem site:pith.science OR site:github.com OR site:trough.jackmccarthy.org`; no exact.
- `"self-confirming equilibrium" Lean theorem site:pith.science OR site:github.com OR site:trough.jackmccarthy.org`; no exact.
- `"Mantel-Haenszel" Lean4 formalization theorem github`; R methods and source papers, not proof assistant.
- `"Cronbach" "alpha" Lean4 theorem formalization github`; Python/R examples and scholarly studies, no precise formalized formula found. Pith search returned article critiques discussing coefficient, not a Lean declaration.
- `"Ding" "VanderWeele" "Lean" formalization bounding factor E-value` and targeted CausalSmith site query; no exact declaration returned.
- `"Dorfman" "group testing" "Lean" formalization Lean4 github`, domain-targeted Pith/DeepMind and grouped Trough queries; no exact.
- `"Bland-Altman" "Lean4" formalization github`; no exact.
- `"Malmquist" productivity "Lean4" theorem formalization github`, Pith domain; unrelated Malmquist–Takenaka functions on Trough (not productivity).
- `"silhouette coefficient" Lean4 formalization theorem github Pith`, `"silhouette" "Lean source" clustering score pith.science`; original paper and ML software, no precise.
- `"Moran" "spatial autocorrelation" Lean4 formalization theorem GitHub`, `"Moran's I" "Lean" theorem formalization OR "MoranI"`; spatial literature but no exact.

Grouped indexed Lean/Trough/Prove2Me/equivalent-name searches supplement these names rather than searching all repositories directly. This is not exhaustive; public sources may change.

## Excluded before drafting (exact prior)
- Expectile: [MathFin Corpus](https://formal-applied-math.github.io/formal-mathfin/corpus.html) exposes exact asymmetric-loss minimizer and coherent-risk definitions (stronger than planned binary specialization).
- Warner randomized response: [CausalSmith Stat.Privacy.Binary](https://causalsmith.org/library/Stat/Privacy/Binary/) exact Boolean-output randomized-response kernel and sharp information bound; public overlap exceeds desired model.
- Nested logit: [DeepMind Formal Papers arXiv:2101.04486, Pith](https://pith.science/paper/2101.04486), exact NestedLogitModel including singleton two-nest concrete example, stronger than planned specialization.


**Excluded original candidate:** EggheCitationThreshold was individually checked but independent review found direct prior B17 public Errata/QuesadaEggheAxiomConflict.lean (capped Egghe g-index and same [4,0] witness). It is not in the final main list. Krippendorff replaces it; no duplicate count. All prior Errata were also screened.

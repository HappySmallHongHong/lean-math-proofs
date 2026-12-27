# Local corpus screen

Bounded case-insensitive alias substring scan, one match per candidate/document. Raw hits in LOCAL_MATCHES.tsv; review for exact mathematical correspondence.

Workbook+Plus SHA256 577430f83caf094f1d9b99c9a3d18d92130fa21e74939d1b528b39c1927a7b0c; 140214 records.

Corpus file counts: {'Workbook+Plus': 140214, 'baseline': 1108, 'Mathlib': 6310, 'ProofNet': 194, 'miniF2F': 494, 'compfiles': 686}

| Module | Workbook+Plus | baseline | Mathlib | ProofNet | miniF2F | compfiles |
|---|---|---|---|---|---|---|
| AalenBinaryAdditiveHazard | 0 | 0 | 0 | 0 | 0 | 0 |
| BirnbaumSaundersQuantile | 0 | 1 | 0 | 0 | 0 | 0 |
| DemingErrorsInVariables | 0 | 0 | 0 | 0 | 0 | 0 |
| GoodTuringCoverage | 0 | 0 | 0 | 0 | 0 | 0 |
| GwetAC1 | 0 | 0 | 0 | 0 | 0 | 0 |
| HampelRedescendingScore | 0 | 0 | 0 | 0 | 0 | 0 |
| HodgesLehmannWalshEstimator | 0 | 0 | 0 | 0 | 0 | 0 |
| KakwaniProgressivity | 0 | 0 | 0 | 0 | 0 | 0 |
| KendallConcordanceW | 0 | 0 | 0 | 0 | 0 | 0 |
| LinConcordanceCorrelation | 0 | 0 | 0 | 0 | 0 | 0 |
| MiettinenAttributableFraction | 0 | 0 | 0 | 0 | 0 | 0 |
| PassingBablokPositiveSlopes | 0 | 0 | 0 | 0 | 0 | 0 |

Baseline Birnbaum hit is only the URL domain of Tversky–Kahneman source reproduction; no exact shared framework.


---

# Batch 20 primary sourced framework studies

Independent mathematical model statements, with named assumptions local to each structure and precise, limited scope. Not full generic original statistical inference/representation results, nor assertions of new foundational axioms.

| Module | Original source and scope | Verified consequences and concrete model |
|---|---|---|
| AalenBinaryAdditiveHazard | Aalen (1989), [A linear regression model for the analysis of life times](https://doi.org/10.1002/sim.4780080803). Binary covariate, risk/death counts at one event time, both risk sets nonempty; weighted least squares increments. | Complete square decomposition, minimizes, cumulative coefficient equals two-group differences, concrete increments. |
| BirnbaumSaundersQuantile | Birnbaum & Saunders (1969), [A new family of life distributions](https://doi.org/10.2307/3212003), positive shape/scale, positive square-root coordinate of fatigue-life transform. | Reciprocal standardized coordinate/time identity, strict monotonicity, quadratic inverse relation, median coordinate. No full measure/distribution formalization claimed. |
| DemingErrorsInVariables | Deming (1943), *Statistical Adjustment of Data*, weighted squared measurement error, known positive variance ratio; fixed candidate affine line. [explicit modern model formula](https://cran.r-project.org/web/packages/MethComp/MethComp.pdf#page=25). | Exactly profile the latent position, squared-error decomposition, minimizing latent coordinate. |
| GoodTuringCoverage | Good (1953), [The Population Frequencies of Species and the Estimation of Population Parameters](https://gwern.net/doc/statistics/order/capture/1953-good-2.pdf#page=3), §2; singleton fraction and missing mass, two-species iid expected quantities, arbitrary sample size n+1. | Exact one-sample-behind unbiasedness and strict positive bias for estimating same-size missing mass, nondegenerate model. |
| GwetAC1 | Gwet (2008), [Computing inter-rater reliability and its variance in the presence of high agreement](https://doi.org/10.1348/000711006X126600), two raters and binary categories; separate expected-agreement baseline. | Chance term ≤1/2, bounds for high agreement, concrete kappa paradox (negative kappa despite 0.9 observed agreement and high AC1). |
| HampelRedescendingScore | Hampel (1974), [The Influence Curve and Its Role in Robust Estimation](https://doi.org/10.1080/01621459.1974.10482962), three-part score with strict positive thresholds; explicit formula also [Shevlyakov et al. 2008, p2908](https://www.geocities.ws/gshevlyakov/Georgy_Shevlyakov_selected_publications_1997-2008/2008_Redescending_M_Estimators_JSPI.pdf#page=4) with printed interval typo separately corrected. | Upper bound on positive score, descending intermediate threshold region, rejection beyond upper threshold, numerical model. |
| HodgesLehmannWalshEstimator | Hodges & Lehmann (1963), [Estimates of Location Based on Rank Tests](https://doi.org/10.1214/aoms/1177704172); one-sample median of Walsh averages (diagonal included), n=3. | Sorted middle positions, closed formula, affine equivariance, nontrivial asymmetric sample. |
| KakwaniProgressivity | Kakwani (1977), [Measurement of Tax Progressivity: An International Comparison](https://doi.org/10.2307/2231833), two equal population groups, pretax rank retained after taxation, positive totals, concentration/Gini difference. | Exact sign criterion comparing two relative tax rates; redistributive decomposition, concrete progressive tax. |
| KendallConcordanceW | Kendall & Babington Smith (1939), [The Problem of m Rankings](https://parsmodir.com/wp-content/uploads/2015/03/Kendall.pdf#page=2), DOI10.1214/aoms/1177732186; two judges, three untied ranked objects. Centered ranks with sum zero, squared norm two and values −1,0,1. | Concordance equals (1+Spearman rho)/2; bounds, exact perfect agreement and partial agreement model. |
| LinConcordanceCorrelation | Lin (1989), [A Concordance Correlation Coefficient to Evaluate Reproducibility](https://doi.org/10.2307/2532051), two equally weighted paired measurements represented as means plus signed deviations, nonzero joint variation. | Bounds, perfect concordance iff location/deviation coincide, shifted measurement example. |
| MiettinenAttributableFraction | Miettinen (1974), [Proportion of Disease Caused or Prevented by a Given Exposure, Trait or Intervention](https://jhanley.biostat.mcgill.ca/c609/material/Miettinen1974.pdf), DOI10.1093/oxfordjournals.aje.a121617; two strata, counterfactual nonexposed risk assumed measured within strata, standardized morbidity ratio. | Case fraction × (1−1/SMR) identity, stratified case-weighted identity, concrete confounded crude direction reversal. Math expected counts, not causal empirical inference. |
| PassingBablokPositiveSlopes | Passing & Bablok (1983), [A New Biometrical Procedure](https://doi.org/10.1515/cclm.1983.21.11.709), three samples strictly ordered on both measurements, positive slopes so shifted median ordinary; no ties or excluded −1 slopes. [Algorithm details](https://www.itl.nist.gov/div898/software/dataplot/refman1/auxillar/pb_fit.htm). | Long-span slope lies between adjacent slopes, median under this exact scope, reciprocal upon swapping measurement methods, nontrivial example. |


---

# Bounded public screening

Framework names, aliases, author/title and subject queries combined with Lean/Lean4/theorem/GitHub/Pith/CSLibFrontier/ATLAS/Trough and statlean4. Actual matching mathematical statements and source systems excluded even if theorem not proved. Text hits from R/Python, author name or general statistics frameworks are not exact Lean proofs. Search results depend on indexing; private/unindexed proofs are not exhausted.

- Lin concordance correlation coefficient / CCC versus Pearson: Pith2506.02082 discusses mislabeled Pearson in an ML paper, not actual general Lin-framework proof. [Source](https://pith.science/paper/2506.02082). Earlier Scarsini concordance pertains to copula rank concordance, not Lin's location-biased paired measurement moments.
- Deming errors-in-variables/profile least squares; Passing–Bablok shifted median/positive slope; Kendall W coefficient of concordance (not Kendall tau or permutation distance); Birnbaum–Saunders fatigue-life distribution. Exact aliases searched. No matching Lean system found.
- Aalen binary additive hazard versus publicly formalized Cox and Kaplan–Meier: statopia/statlean4 and ATLAS already cover Cox and KM, and those are not counted. Aalen exact additive two-risk-set least squares profile not located.
- Good–Turing singleton missing mass/coverage: Pith2509.07355/2506.05497/2604.12015 mentions Good–Turing probability-estimation algorithms or application, no exact missing mass leave-one-out expectation theorem found. Krichevsky–Trofimov is excluded exact public proof.
- Gwet AC1 chance baseline, earlier B19 Warrens general chance correction of mixed fixed coefficients is distinct: AC1 actual marginal prevalence formula has specific bound and concrete contrast with Cohen kappa.
- Kakwani tax progressivity / redistribution / concentration; prior Gini inequality, equal sacrifice taxation and related welfare indices distinct from rank-preserving concentration-minus-Gini identity.
- Hodges–Lehmann one-sample Walsh averages (not generic median), Hampel redescending three-part score (not Huber score nor generic influence functional). Pith2604.23619 has Hampel influence-function theorem for a different weak-moment estimator and is disclosed as related; exact three-part score not identified.
- Miettinen attributable fraction/etiologic fraction/standardized morbidity ratio: public Lean exact search negative; distinct stratified case-weighted formula and confounding example. Public math/epidemiology papers not Lean formalizations.
- Jain fairness direct prior Pith2412.05143 found general Jain index and exact relation to epsilon fairness. Conservative exclusion even though our exact theorem emphasized augmentation. Replaced by Miettinen; no prior system counted.


---

# Batch20 supplementary sourced frameworks (eight)

Each named item is a scoped definition plus independently written consequences/models, not an assertion that new mathematics has been invented. No additional global axioms introduced. The declared target is the actual Lean statement, not every result in the source paper. 

| File | Source and exact scope | Derived content/model |
|---|---|---|
| AndersonAlmostSemicleanRing | Anderson & Nitin, *A generalization of semiclean rings*, [DOI](https://doi.org/10.1080/00927872.2019.1710177), abstract and definitions. Commutative ring specialization; regular summand plus positive-power periodic summand. | In finite commutative rings regular summands are units, so almost semiclean iff semiclean; all integral domains almost semiclean; integers model. |
| BadawiWeaklyTwoAbsorbingIdeal | Badawi–Darani, [On weakly 2-absorbing ideals](https://ayman-badawi.com/FILES/WAI%20as%20in%20Houston%20J.pdf), definition and triple-zero theorem. Proper ideal, nonzero triple product in ideal implies one of all three pair products belongs to ideal. | A triple-zero annihilates one or two ideal factors as specified, and three arbitrary ideal elements multiply to zero if weak but not ordinary 2-absorbing. Zero ideal in Z/8 is weak, not ordinary. Distinct from Batch19 weakly one-absorbing prime (nonunit hypothesis, only one pair or last factor); not just a rename. |
| DegreeEquitableDomination | [Degree equitable domination in graphs](https://imi.pmf.kg.ac.rs/kjm/pub/13087064440837_kjom35__1__-17.pdf), finite simple graph; outside vertices have an inside neighbor within one degree. | Equitable implies ordinary; exact equivalence on regular graphs; vertices with no equitable adjacent neighbor forced in; K1,3 ordinary center fails equitable domination. |
| LevineGeneralizedClosed | Levine (1970) [original DOI](https://doi.org/10.1007/BF02843888); exact definition explicitly restated in [On the Unified Concept of Generalizations of Λ-Sets §2](https://www.mdpi.com/2073-8994/16/5/527). | Closed implies g-closed, binary unions g-closed, T1 equivalence; indiscrete two-point singleton g-closed but not closed. |
| QuasiKNormalRing | Kumar, Napoleon, Deka and Helen, [Quasi-k-normal ring](https://doi.org/10.22199/issn.0717-6279-4849), abstract and corner characterization; arbitrary associative unital ring, k≥2. Given nilpotent a and k-potent e with ae=0, eaRe=0. | Complete iff (eR(1-e^{k-1})Re=0); all commutative rings satisfy, with integer k=3 example. Different from earlier Wei-Li weakly normal ring, k-potent arbitrary. |
| RestrainedDomination | Domke et al., [Restrained domination in graphs](https://doi.org/10.1016/S0012-365X(99)00016-3), definition in abstract. Every outside vertex must have both inside and outside neighbor. | Outside degree ≥2; degree ≤1 forces membership; triangle singleton valid, 2-vertex edge singleton invalid. Distinct from signed total and degree-equitable domination. |
| WeaklyPresimplifiableRing | Anderson–Chun, [Associate elements in commutative rings](https://doi.org/10.1216/RMJ-2014-44-3-717); also [On Weakly Présimplifiable Group Rings](https://journals.yu.edu.jo/jjms/Issues/Vol15No42022PDF/15.PDF#page=3). For a=ab, a=0 or b regular. | Exact criterion for nonregular b: 1−b regular. No nontrivial idempotents; domains and Z/4 model; ℤ×ℤ fails. |
| WehrungWeaklyDistributiveHom | Wehrung, [A solution to Dilworth's congruence lattice problem](https://arxiv.org/pdf/math/0601059), §2 and [author lecture p49](https://wehrungf.users.lmno.cnrs.fr/fichiers/07CLP_Pres.pdf#page=49). Join-preserving f, f(x)≤y∨z implies x≤u∨v with f(u)≤y and f(v)≤z. | Composition closed using monotonicity from join hom; Bool×Bool projection satisfies; diagonal Bool→Bool×Bool fails. |

## Public prior-art screening
Bounded search 2026-12-27 UTC (workspace system date as available); checked baseline B19's 1102 source names and Mathlib plus pinned compfiles, ProofNet, miniF2F with exact named/alias regex; canonical combined Workbook/Plus Python scan 140214 records; each of the eight listed name/alias fingerprints yielded zero hits. Public targeted searches for terms + Lean, GitHub/Pith/ATLAS/Trough/Topology by Example (topology), with related frameworks checked, no exact match identified for the final eight. This is not proof of global absence. Public ordinary mathematics exists and is credited.

**Excluded**: originally proposed Veličko θ-closure is already declared in [TopologyByExample QagtPartQ3](https://topologybyexample.com/lean/OpenProblems/QagtPartQ3.html) and related stronger results; excluded instead of rebranding. Weakly présimplifiable replacement is separately sourced. Existing Batch19 weakly one-absorbing prime and weakly normal ring explicitly not represented as the same frameworks as Badawi or quasi-k-normal. 


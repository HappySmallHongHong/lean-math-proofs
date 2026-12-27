# Batch 20 independent lightweight review / 第二十批独立轻审

Reviewed the selected 60 exact source-specific modules: 10 arithmetic/number theory competition, 10 geometry/combinatorics competition, 10 analysis journal, 10 discrete/algebra journal, 12 primary specialized frameworks and 8 supplementary specialized frameworks. The reviewer authored the latter eight, so those eight receive the root's independent compiler/source review, not a claim of independent self-review. Scope is source correspondence, bounded prior-art screen, explicit assumptions, and exact final root compile/axiom logs; not a separate deep proof of all propositions.

All 60 final staged files were byte-for-byte checked against author source files and the actual independent strict logs (Lean4.19 warningAsError). All 169 reported dependencies are exclusively standard foundational axioms or no axioms. All 3 standalone errata proofs likewise exactly matched source and root log SHA, with 9 standard dependency reports. No sorryAx, native_decide, global extra axioms, or unclosed placeholder found. Public search covered complete canonical Workbook+Plus 140214, baseline 1102, pinned Mathlib and three public benchmark repositories, plus indexed public source/formula aliases with Lean/Pith/ATLAS/Trough/CSLib etc. Exact prior statements, including unfinished ones and directly subsuming formulations, excluded when identified. No claim that this is a worldwide-first list, nor that the paper results are new mathematical discoveries. Generic mathematical libraries used as tools.

## Source and exclusions

* Numbers: ten current COMC 2006–09 files matched official exam source descriptions. Reviewed COMC2007B1 all four subparts (genuine real common ratio); COMC2009A5 paths from initial A, recursion enumerates all valid length-20 transition traces; COMC2009B4ab positive least triangular index and arbitrarily large odd witnesses, explicitly excludes c; COMC2006B4a closest fraction excluding 3/7 (positive numerator and denominator<100). COMC2007A4 exact Workbook Plus47614 and COMC2008B3 same-formulation Workbook37139/Plus79427/45470 excluded. Generic divisibility facts not claimed new.
* Geometry: ten FGH 2003–05 files matched organizer source manifest; checked Cartesian/finite representation scopes, including both closed-slice h=2 or10 and separately nondegenerate circular slice h=2, matching organizer solution. Toothpick normal-play and color transition are exact finite inductive models; geometry computational area/perimeter statements not synthetic diagram formalizations. Same general Pythagorean parity facts do not imply exact problem prior.
* Discrete journals: ten source labels and definitions checked; Kurlberg overlap integer cutoff explicitly scoped; weak n-potent nil-clean finite product result distinct from Batch12 commutative weakly nil-clean definition; Juras full circle group operation with triple products zero; PBW compatibility hypothesis explicit; D-ring source condition plus regularity, commutativity conclusions not claimed beyond sources. No direct precise prior identified in indexed search.
* Analysis: eight main analysis sources and two independent supplemental statements checked; two Mishra modules use same series but prove separate bounds vs Turán relation, neither merely recites the other. Search exact DOI+Lean negative. All ten selected statements accounted for.
* Axiom main: twelve source scopes checked, e.g. Kakwani only two strata with retained income rank, Deming profile for fixed affine line, Passing–Bablok only 3 ordered observations with positive slopes, no claim for general shifted-rank/tied case; Birnbaum–Saunders coordinate inverse not full distribution formalization. Jain general score exact public Pith2412.05143 excluded. Pith2604.23619 Hampel influence function is not the three-threshold score.
* Supplement: author's eight source map in axiom_supp/MANIFEST.md; all eight strict and 30 axiom reports from author's actual logs, root independent checks complete. Veličko theta-closure prior TBE excluded. Primary source Degree Equitable Domination Def2.1 exactly matches degree difference predicate, Thm2.1 regular special case. Wehrung author lecture p49 explicitly uses ≤, not equality. 
* Verified erratum: visually inspected Shevlyakov et al 2008 JSPI p2908 author copy, branch 3 printed range a≤|x|≤b duplicates branch 2, gaps b<|x|<r. Correct b≤|x|≤r; original source allows a≤b, the final corrected companion covers a≤b, including equality. Companion separately root verified and not counted as main.

## Additional final-source checks

- Hypatia2003Q3's organizer solution p7 includes both 2 and 10 cm, explicitly noting tangency/vertex at10. Flagged scope on the initial interior-only theorem; updated final code now establishes complete closed interval iff h=2 or10, and separately nondegenerate h=2. 
- Jekl's parabolic trig derivatives were a reserve only (not counted); Phung–Huy Lemma2.6 publisher printed p629 verified exact log² auxiliary sign. Tóth et al Theorem2(i) publisher page DOI10.3390/math13050696 exact arbitrary positive exponent sum bound verified; the separate convergence exponent is not claimed. Dragomir interpolation Prop1 distinct from first weighted radius inequality.
- Khashan–Handam Def2 and Prop3 p31–32, DOI10.1501/Commua1_0000000859 (online2017, issue2018), indexed publisher confirms original universal nil-involution property and equivalence with weak n-nil clean under nonunit principal-ideal hypothesis. Source proof applies hypothesis to arbitrary a. Companion Z/3 at n=3 and r=1 invalidates universal converse exactly; corrected nonunits right-ideal theorem proved, no assertion of formal left-side case. Forward direction not discredited.
- Guerrini et al Thm5.3 Eq7 printed p1026 visually inspected: fixed-operator bound is affine in κ, printed interior ratio does not generally minimize it. Companion exact general argmin endpoint iff and scalar admissible continuous sqrt factors; M1=257/16 M2=17/4 κ=68/325, strict better κ=0. Limited to fixed-operator bound; article-wide findings not claimed.
- Hampel typo independently confirmed in exact displayed piecewise expression on p2908, including 0<a≤b<r. Corrected nonnegative residual graph uses b≤|x|≤r, both overlapping point and uncovered interval formalized; source odd reflection provides negative residual analogue. No copyright PDF redistribution.

## Exact main file checks (60)

| Group | Exact staged file | Axiom reports | SHA256 | Source path |
|---|---|---:|---|---|
| axiom_main | AalenBinaryAdditiveHazard.lean | 4 | `e9a6e45bbcfab8487aa59f2d65b261cafb9b69ea92f33413430bddab5ecce4ac` | axiom_main/AalenBinaryAdditiveHazard.lean |
| axiom_main | BirnbaumSaundersQuantile.lean | 6 | `ca6891339fb04252e14a5c183c064d9d7739ec89f6d524b23062d4b4d687fcde` | axiom_main/BirnbaumSaundersQuantile.lean |
| axiom_main | DemingErrorsInVariables.lean | 5 | `14e85439173dd91587d3059d358a3607059a6dbdfc754aae0708aabd5d7d40ed` | axiom_main/DemingErrorsInVariables.lean |
| axiom_main | GoodTuringCoverage.lean | 4 | `fd86528e00638c114f87c128706cef6330f0e6e108d6807031562be681908875` | axiom_main/GoodTuringCoverage.lean |
| axiom_main | GwetAC1.lean | 4 | `1b18c9f5a8a9938194f270b08a43c307d65552cc32d82065140bac9595335552` | axiom_main/GwetAC1.lean |
| axiom_main | HampelRedescendingScore.lean | 5 | `b769cd6b9ab4bbe7396f696c4b85e43b0d3e29112d3eed8c2fda5aa1de535921` | axiom_main/HampelRedescendingScore.lean |
| axiom_main | HodgesLehmannWalshEstimator.lean | 4 | `85660296af8c4e3346fc163febbc97ebb84e1ff4b916c08f034541b56f0105d5` | axiom_main/HodgesLehmannWalshEstimator.lean |
| axiom_main | KakwaniProgressivity.lean | 4 | `437e2d5cfe8ed4137ceb71e6c2e4ec0d31ab7e06bce4de91f9359c0c7d12b702` | axiom_main/KakwaniProgressivity.lean |
| axiom_main | KendallConcordanceW.lean | 4 | `d00e3cab7c6dddb2d9e2aa324aabacf6535a6f4ea26dbb6e57992c64e9829240` | axiom_main/KendallConcordanceW.lean |
| axiom_main | LinConcordanceCorrelation.lean | 4 | `b3eeb3a9161dbc05ef43eebe37226d7b16d4eed6bc5737eb02454111b0bdcaac` | axiom_main/LinConcordanceCorrelation.lean |
| axiom_main | MiettinenAttributableFraction.lean | 5 | `94a68949abb22f59383aa87fe2270a47314f1b91f2d9fa8f8af9ef9193536b7e` | axiom_main/MiettinenAttributableFraction.lean |
| axiom_main | PassingBablokPositiveSlopes.lean | 4 | `f2ffb03b23546aec7118765208a80f67bf4670b97914ea307c3975d0024aa4dc` | axiom_main/PassingBablokPositiveSlopes.lean |
| axiom_supp | AndersonAlmostSemicleanRing.lean | 2 | `66d3e7aa46e26eb8da26568afea9f77a234e87baff93b42dc95477ad0b0f1420` | axiom_supp/AndersonAlmostSemicleanRing.lean |
| axiom_supp | BadawiWeaklyTwoAbsorbingIdeal.lean | 6 | `e7d644ee26c832b4f9e1d70701f231eebc10f1e9b79717611e979f09a3d41b38` | axiom_supp/BadawiWeaklyTwoAbsorbingIdeal.lean |
| axiom_supp | DegreeEquitableDomination.lean | 4 | `0854136b64c28a487adb9de52f56e1a0213b81df372420f6523486efec495a9d` | axiom_supp/DegreeEquitableDomination.lean |
| axiom_supp | LevineGeneralizedClosed.lean | 3 | `743297c2f541c68285e5afbccae0bb2678b4abb1a4a3e21ef3f22fb5ccf3175d` | axiom_supp/LevineGeneralizedClosed.lean |
| axiom_supp | QuasiKNormalRing.lean | 3 | `01744e1c82b3f2420e17f38a2148e9fdcaf4e61b38f977d2cdb58d81a247135c` | axiom_supp/QuasiKNormalRing.lean |
| axiom_supp | RestrainedDomination.lean | 4 | `a608c06f660d1edc01d3c94fc6bada09f603e3a9602262e5593859220dce0c4a` | axiom_supp/RestrainedDomination.lean |
| axiom_supp | WeaklyPresimplifiableRing.lean | 5 | `ea5a493437b065f4becd6179e0679c49ccf99208a31196f329b8c5dcd6812d5e` | axiom_supp/WeaklyPresimplifiableRing.lean |
| axiom_supp | WehrungWeaklyDistributiveHom.lean | 3 | `23a8fab66695ef89c8398b3a9bb2b4b2761cb9664905b829c882e6c3a56f8660` | axiom_supp/WehrungWeaklyDistributiveHom.lean |
| journal_analysis | DragomirWeightedRadiusInterpolation.lean | 1 | `73dbc8eee37285ab95e89733032fc44f48ad48fd41450275674e1c6b6310f9ea` | journal_analysis/DragomirWeightedRadiusInterpolation.lean |
| journal_analysis | DragomirWeightedRadiusUpper.lean | 1 | `a410911349bb7faace06c02b321c2613ad63ff62964f6a94e1077de6cabecbd2` | journal_analysis/DragomirWeightedRadiusUpper.lean |
| journal_analysis | HorvathPseudoInverseIteration.lean | 1 | `629d6e00e95f0df5697ac6ce43e84ebe44ef146ea5bbd59a20dac3955a0040d1` | journal_analysis/HorvathPseudoInverseIteration.lean |
| journal_analysis | MishraPolylogBounds.lean | 1 | `0e0b5595869767a9a758fa4ba06ce6f5c205f00d6b64fc19eb2affc276b04e3a` | journal_analysis/MishraPolylogBounds.lean |
| journal_analysis | MishraPolylogTuran.lean | 1 | `bd69c316d33aa49342987a38517f0f9e1e45f2fbd2f01abf54d7a05a3d8d55bc` | journal_analysis/MishraPolylogTuran.lean |
| journal_analysis | MoradiComplexRhombicPhase.lean | 1 | `e45f818b37adb5b025485b1929a0b1f1a32c90f54643a0963e7564e4899c9745` | journal_analysis/MoradiComplexRhombicPhase.lean |
| journal_analysis | PhungHuyKantorovichAuxiliarySign.lean | 1 | `32e9b6adfe3d1da9a709fba8c52fc97c7c8810c0e4e0d1701c7012704ef3c507` | journal_analysis_supp_geo/PhungHuyKantorovichAuxiliarySign.lean |
| journal_analysis | PhungHuyLogarithmicSign.lean | 1 | `5da64948b160b6748d2d2923bdf9081aed957dd859263af2c1fc04214d9d4f73` | journal_analysis/PhungHuyLogarithmicSign.lean |
| journal_analysis | RenTransformedEndpointGap.lean | 1 | `a7e3d7b1d43e0f62fa7363f72f31e9a7a4eaf0c87e28f16ec80ef2a74ccfdbf4` | journal_analysis/RenTransformedEndpointGap.lean |
| journal_analysis | TothMeanSequencePowerSeriesBound.lean | 2 | `c42ca8c151ff68e72d3bb2377f60e03e03fbc06ab811782d396b3ec122371056` | journal_analysis_supp_seq/TothMeanSequencePowerSeriesBound.lean |
| journal_discrete | AbuKhuzamRegularDRing.lean | 2 | `ae594dee97f9a6543dab65377c9258bfe30a6bee69df12c09173063d926bbbef` | journal_discrete/AbuKhuzamRegularDRing.lean |
| journal_discrete | HarmanciStarBooleanLike.lean | 2 | `94e70a0b7c216997c7e3922d667cda6e10a81065239bf863a9084851e4b5fa96` | journal_discrete/HarmanciStarBooleanLike.lean |
| journal_discrete | JurasCircularCommutator.lean | 5 | `f799f1bee563f545bf0c94202d69939a43b6577e5b30b08eee864a7e2c6f486d` | journal_discrete/JurasCircularCommutator.lean |
| journal_discrete | KhashanWeakNPotentProduct.lean | 5 | `3cbee8110113976665a05ba560dcd490a9c582703c58e1fb6d47a2636b86c23e` | journal_discrete/KhashanWeakNPotentProduct.lean |
| journal_discrete | KurlbergSumFreeOverlap.lean | 2 | `756d1edbbd0497cf15357740d3f201db111fc348cd1160a53e9e859b9880fb50` | journal_discrete/KurlbergSumFreeOverlap.lean |
| journal_discrete | PBWCompatibleIdempotents.lean | 1 | `f0aefe2d1593b75ccee5612ab5c21b33f6dbe1c8c3359263d0d90c705f30cdac` | journal_discrete/PBWCompatibleIdempotents.lean |
| journal_discrete | TinWeakNilCleanQN.lean | 4 | `db45b714871f2871a2778acfdee19ffcfb3b6b49ba0c5d96faac9bb4f6ab44cb` | journal_discrete/TinWeakNilCleanQN.lean |
| journal_discrete | TrevinoBalancedCongruence.lean | 3 | `d319bfa1a5fa67f04e6160fcc2e0def07752a06b2c7149a84948bdcaf5fab2a3` | journal_discrete/TrevinoBalancedCongruence.lean |
| journal_discrete | WeakNilCleanIndexTwo.lean | 2 | `27eb8abaef9d07917382082571e36dc27fa361eda510055d064c276c6e43a568` | journal_discrete/WeakNilCleanIndexTwo.lean |
| journal_discrete | ZabavskyClearScaling.lean | 2 | `56baef15e7681fb6695f8db26fa4f2896c59921b757e0ca1c1f96361e6eb8514` | journal_discrete/ZabavskyClearScaling.lean |
| problems_geo | Fryer2003Q4b.lean | 2 | `438b299f2c2c03ed0525a5c0a0e3f0682682758a3a12aa4dc709d223da236a4f` | problems_geo/Fryer2003Q4b.lean |
| problems_geo | Fryer2005Q4b.lean | 2 | `832a2cf70d52033929afb0179a512a5261961f1d48d42178cccc9b88abb7de6a` | problems_geo/Fryer2005Q4b.lean |
| problems_geo | Galois2003Q4b.lean | 1 | `f038038213a9dfa3f404a3ea581ade8edc37267aa3c514463e0f00e5f81b1879` | problems_geo/Galois2003Q4b.lean |
| problems_geo | Galois2005Q4b.lean | 3 | `870916b33c46f46a3d4615a7b3193d747d11d5958c9c1b44e477e7e7b0efe54d` | problems_geo/Galois2005Q4b.lean |
| problems_geo | Hypatia2003Q3.lean | 2 | `2dc74f85444744e99fbc280e1328484d5df93082bdc297fde3e75c91d07a9d32` | problems_geo/Hypatia2003Q3.lean |
| problems_geo | Hypatia2003Q4c.lean | 2 | `8fa9e0f96fe64f5be9ad9248eb425e4cf21f766e2fc4b46daa055cf20d101ba5` | problems_geo/Hypatia2003Q4c.lean |
| problems_geo | Hypatia2004Q3b.lean | 1 | `d93707c919c4bc4d394a8c5d53d637b88b97c6f17df85aacc5c657cdba0132f6` | problems_geo/Hypatia2004Q3b.lean |
| problems_geo | Hypatia2004Q4c.lean | 1 | `f9541467c56a2df5e2b3de75fb2ee3833db198e1d9402c8e42f396564a3953bb` | problems_geo/Hypatia2004Q4c.lean |
| problems_geo | Hypatia2005Q2c.lean | 6 | `b4ac93aa024086b794cf546905d35ce91ca3e98b7ac74b8843940e87f113dab7` | problems_geo/Hypatia2005Q2c.lean |
| problems_geo | Hypatia2005Q3b.lean | 1 | `172c1f4c7cea4e65e77ed347e55d92cadc15241f9f446beb236415646cf67a12` | problems_geo/Hypatia2005Q3b.lean |
| problems_number | COMC2006A4.lean | 1 | `15adb2a445fa22a536a964e84d8c791383fdba40acc98de66210d3be7b7f02fa` | problems_number/COMC2006A4.lean |
| problems_number | COMC2006A7.lean | 2 | `65d89eb529a38daf349631a7c0bc26ea7ff8c6ec6e2c2c3acbb2dc7e63436039` | problems_number/COMC2006A7.lean |
| problems_number | COMC2006B4a.lean | 3 | `f35dc08996579fbde6def0b5bfb56c62707b6977ce24c521aeaf99d1f81a441f` | problems_number/COMC2006B4a.lean |
| problems_number | COMC2007A5.lean | 2 | `75f225e2107919aa4e40e26c08f0ef48c53f087b727b6dd9729aaf9361e83428` | problems_number/COMC2007A5.lean |
| problems_number | COMC2007A7.lean | 1 | `b5ef6e9969d5773dc59212b305df4c64ecaa948fcd43a11113c39518a5e8bee2` | problems_number/COMC2007A7.lean |
| problems_number | COMC2007B1.lean | 4 | `fafa824a84fa0ff02fbef087affe54dfc54e778ad830c4154058359e0be744df` | problems_number/COMC2007B1.lean |
| problems_number | COMC2008A8.lean | 3 | `e1ea1b6c426e35292008734d980435f124c4510f725cf54b6a03447d4f9f6f0b` | problems_number/COMC2008A8.lean |
| problems_number | COMC2009A2.lean | 2 | `1ec0ef482764711d5c59bc9ad963891ee1077bebfdac604d7c8c4665a3451de6` | problems_number/COMC2009A2.lean |
| problems_number | COMC2009A5.lean | 3 | `769347c97e66b004209d0bd359e727da09c9410e72b4bb9c0411a2d86403e0bf` | problems_number/COMC2009A5.lean |
| problems_number | COMC2009B4ab.lean | 5 | `e3b4876059f7227da517b197cfdde4a05605b72cb63583f2b993701acde7deef` | problems_number/COMC2009B4ab.lean |

## Exact standalone errata checks (3)

| Companion | Axiom reports | SHA256 |
|---|---:|---|
| KhashanNilInvolutionErratum.lean | 3 | fd6d4ecb7a7e7dbf5cba08aa3b5be9739bf4ec37b65844318a54997228269ee3 |
| GuerriniBerezinOptimalParameterErratum.lean | 3 | ba3c832ebe1e0af1f2317626c279ee81922051c45844fc5c37cfb8cd33c64a09 |
| ShevlyakovHampelIntervalCorrection.lean | 3 | f567cbc6ddb6d8054e53ab3399f90f1760131635e484bafd95c026649f34da47 |

Cumulative target counts after successful integration: 1162 main modules, 67 source-correction notes and 53 standalone companions.

Integrated aggregate build: actual lake build EXIT=0; 4039 jobs for 1162 main modules.

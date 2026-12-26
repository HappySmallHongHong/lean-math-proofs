# Public exact/alias screening, 2026-12-26

For each named phrase below, conducted ordinary web searches with Lean/theorem/formalization, plus targeted public index searches of github.com, pith.science, lefttosolve.com, prove2.me, topologybyexample.com, leanprover-community.github.io and cslib.io; reviewer independently checked candidate frameworks and known specialized libraries. Also screened fixed Mathlib, baseline, compfiles, ProofNet, miniF2F and full Workbook+Plus text separately. Search scope is limited; no first-ever claims. Excluded frameworks and exact prior links in excluded/README.md.

| Module | Search phrases and aliases | Disposition |
|---|---|---|
| BooleanLikeAlgebra | Boolean-like algebra, Church algebra, nBA, selector algebra | no exact finite-dimensional selector axioms found; usual Boolean algebra n=2 excluded by chosen dimension≥3 context; ordinary Boolean algebra known. |
| CausalSite | causal site, Christensen Crane, cutting completion | no exact public Lean found; known causal sets only related, the region-powerset corrected system is distinct. |
| ChermakPartialGroup | Chermak partial group, locality, word product domain | no exact public Lean framework located; Stallings pregroups use pair domain and different axioms. |
| DeficientTopologicalMeasure | deficient topological measure, Aarnes topological measure, Butler, regularity | ordinary measure/outer measure and capacities related; no exact DTM found. |
| FiniteDifferenceStructure | finite equal interval measurement, signed difference structure, Suppes | other axiomatic measurement literature returned, no exact public Lean identified. |
| FuzzyDivergence | fuzzy divergence measure Montes Couso, union intersection contraction | previous fuzzy similarity nested relations distinct, this requires all simultaneous union/intersection contractions and zero diagonal; no exact corresponding definition found. |
| FuzzyScalarCardinality | scalar cardinality, fuzzy cardinality, sigma count, Wygralak | finite sum and crisp cardinality standard, no exact P1–3 axiomatic structure found. |
| FuzzySpecificity | fuzzy specificity measure, Yager | unrelated NetFACS similarity hits; not fuzzy entropy or two-argument similarity, no exact three laws found. |
| HjelmslevPlane | projective Hjelmslev plane, Hjelmslev geometry | ordinary projective plane known; canonical image and multiple-incidence neighbor relation distinct, no exact Lean found. |
| InterfaceAutomaton | interface automata, de Alfaro Henzinger, alternating simulation | Coq certIA https://github.com/suncongxd/certia prior non-Lean; previous modal transition system uses must/may, not input/output contravariance. |
| KronheimerPenroseCausalSpace | Kronheimer Penrose causal space, horismos, causal chronology | spacetime causality and causal sets related; no exact KP abstract two-ideal structure found. |
| MultiNormedSpace | multi-normed spaces, Dales Polyakov, multi-norm | ordinary norm, operator norm and matrix norm known, no exact all-arity A1–4 found. |
| PovertyMeasure | poverty measure, poverty index, Foster Greer Thorbecke, poverty gap | economics libraries and ordinary weighted mean related; no exact selected poverty-gap axioms found. |
| PriceIndexTests | price index, Fisher tests, Lowe index, time reversal, Diewert | no exact fixed-basket axiom structure found. |
| ReferentialSuccess | referential success measure, Marín Yager fuzzy target | linguistic/referential bibliography false positive, no exact Lean found. Separate specificity measures do not have target-indexed scoring. |
| SequentialConvergenceSpace | sequential convergence space, subsequential space, Fréchet convergence, sequential envelope | Mathlib SeqContinuous, SeqCompactSpace and Fréchet–Urysohn spaces depend on topological convergence, not arbitrary relation axiomatization; no exact found. |
| SpecializationSemilattice | specialization/specialisation semilattice, Lipparini | standard closure and specialization preorder related, no exact coarser preorder+join laws found. |
| StallingsPregroup | Stallings pregroup, pregroup presentations | public https://github.com/Robby955/discocat-lean-certificates grammatical Lambek pregroup different ordered algebra; no exact P1–5 partial-group presentation found. |
| SuppesFiniteBisection | finite bisection structure, midpoint relation, Suppes equal interval measurement | not general betweenness; ordered midpoint equal-spacing constraints; no exact prior Lean found. |
| SuppesFiniteConjoint | finite additive conjoint measurement, independent paired comparisons, Suppes | no exact Def9 Lean found. |

Local textual screen: only broad `nba` false positive identifiers in Mathlib Cone.lean; no exact named framework in fixed corpus under the recorded patterns. See LOCAL_SCREEN.md.

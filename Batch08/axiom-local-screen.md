# Local screening — 2026-12-26

Pinned Mathlib v4.19 and baseline 382 modules; fixed public compfiles, ProofNet, miniF2F, complete 140,214 Workbook+Plus records (text search, not equivalence oracle). Names and spelling aliases; broad hits can be unrelated. Batch08 excluded from baseline.

## AbstractClone
Regex: `abstract.?clone|clone.?algebra|clone.?theory|arity.?sorted.?clone`

- Mathlib: 0 matching line(s).
- baseline382: 0 matching line(s).
- compfiles: 0 matching line(s).
- ProofNet: 0 matching line(s).
- miniF2F: 0 matching line(s).
- Workbook+Plus: 0 matching line(s).

## AsymmetricNorm
Regex: `asymm?etric.?norm|asym.?norm|asymmetric norm`

- Mathlib: 0 matching line(s).
- baseline382: 0 matching line(s).
- compfiles: 0 matching line(s).
- ProofNet: 0 matching line(s).
- miniF2F: 0 matching line(s).
- Workbook+Plus: 0 matching line(s).

## BishopTopology
Regex: `bishop.?topolog|bishop.?space|bishop.?continuous`

- Mathlib: 0 matching line(s).
- baseline382: 0 matching line(s).
- compfiles: 0 matching line(s).
- ProofNet: 0 matching line(s).
- miniF2F: 0 matching line(s).
- Workbook+Plus: 0 matching line(s).

## ChamberSystem
Regex: `chamber.?system|gallery.?residue|chamber.?gallery`

- Mathlib: 0 matching line(s).
- baseline382: 0 matching line(s).
- compfiles: 0 matching line(s).
- ProofNet: 0 matching line(s).
- miniF2F: 0 matching line(s).
- Workbook+Plus: 0 matching line(s).

## ConeNormQuadrant
Regex: `cone.?norm|vector.?valued.?norm`

- Mathlib: 1 matching line(s). Samples: lean20_env/mathlib4/Mathlib/NumberTheory/NumberField/CanonicalEmbedding/NormLeOne.lean:673:      exact (hx fun w ↦ fundamentalCone.normAtPlace_pos_of_mem ha w).elim
- baseline382: 0 matching line(s).
- compfiles: 0 matching line(s).
- ProofNet: 0 matching line(s).
- miniF2F: 0 matching line(s).
- Workbook+Plus: 0 matching line(s).

## DempsterMassFunction
Regex: `dempster|shafer|basic.?probability.?assignment|belief.?function|dempster.?mass`

- Mathlib: 0 matching line(s).
- baseline382: 6 matching line(s). Samples: lean-math-proofs-batch08/LeanMathProofs/Batch04/XuShaferFinkLemma4.lean:6:/-! Xu, Sun, Chen (2026), New Shafer-Fink type inequalities, Lemma 4. | lean-math-proofs-batch08/LeanMathProofs/Batch04/XuShaferFinkLemma4.lean:10:namespace XuShaferFinkLemma4 | lean-math-proofs-batch08/LeanMathProofs/Batch04/XuShaferFinkLemma4.lean:49:end XuShaferFinkLemma4 | lean-math-proofs-batch08/LeanMathProofs/Batch04/XuShaferFinkLemma3.lean:7:/-! Xu, Sun, Chen (2026), New Shafer-Fink type inequalities for inverse trigonometric,
- compfiles: 0 matching line(s).
- ProofNet: 0 matching line(s).
- miniF2F: 0 matching line(s).
- Workbook+Plus: 0 matching line(s).

## FNormSpace
Regex: `f.?norm.?space|f.?norm|scalar.?continuity|nonhomogeneous.?norm`

- Mathlib: 1609 matching line(s). Samples: lean20_env/mathlib4/Mathlib/Geometry/Manifold/BumpFunction.lean:8:import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace | lean20_env/mathlib4/Mathlib/Geometry/Manifold/Complex.lean:117:  eq_of_norm_eq_of_norm_add_eq H₁ <| by simp only [H₂, SameRay.rfl.norm_add, H₁, Function.const] | lean20_env/mathlib4/Mathlib/Geometry/Manifold/ContMDiffMap.lean:6:import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace | lean20_env/mathlib4/Mathlib/Geometry/Manifold/Instances/Sphere.lean:127:    simp only [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, this,
- baseline382: 1 matching line(s). Samples: lean-math-proofs-batch08/LeanMathProofs/Euclid2026Q8a.lean:22:def normSq (x y : ℝ) : ℝ := x^2 + y^2
- compfiles: 10 matching line(s). Samples: lean60_batch02_geometry_screen/compfiles/Compfiles/Imo2002P2.lean:195:    apply (hi.wbtw.sameRay_vsub_right.symm.trans (ray hbc ha hab heq hside) ?_).eq_of_norm_eq | lean60_batch02_geometry_screen/compfiles/Compfiles/Imo1964P5.lean:95:private def normal (e : Edge) := sample e.1 - sample e.2 | lean60_batch02_geometry_screen/compfiles/Compfiles/Imo2011P6.lean:74:noncomputable def normal (a b n : V) := Submodule.reflection (ℝ ∙ (a-b)) n | lean60_batch02_geometry_screen/compfiles/Compfiles/Imo2023P6.lean:312:  have huu : inner ℝ u u = s ^ 2 := by rw [real_inner_self_eq_norm_sq, hf.norm_left]
- ProofNet: 2 matching line(s). Samples: lean60_batch02_geometry_screen/ProofNet/eval/results/proofgpt-6.7b_6shot_formalize/Dummit-Foote.lean:111:theorem exercise_4_4_8anormal_subgroup_of_normal_subgroup_of_normal_subgroup_of_normal_subgroup_of_normal_subgroup_of_normal_subgroup_of_normal_s | lean60_batch02_geometry_screen/ProofNet/eval/results/pythia-1.4b_6shot_formalize/Herstein.lean:55:theorem exercise_2_7_7homomorphism_of_normalizer_of_normalizer_of_normalizer_of_normalizer_of_normalizer_of_normalizer_of_normalizer_of_normalizer_of_no
- miniF2F: 0 matching line(s).
- Workbook+Plus: 3 matching line(s). Samples: 416620:        "natural_language_statement": "Given the hint: $\\frac{2a}{b}+\\frac{b}{c}\\ge 3\\sqrt[3]{\\frac{a^2b}{b^2c}}$, prove the inequality $ \\frac{a}{b}+\\frac{b}{c}+\\frac{c}{a}\\geq\\frac{a+b+c}{\\sqrt[3]{abc}} $ using the method of no [. | 868104:            "refine' ⟨∑' n : ℕ, x^n / (3^n * n^2), _⟩\nsimp only [hx, tsum_geometric_of_norm_lt_1, tsum_mul_right, tsum_geometric_of_lt_1]", | 1223842:        "natural_language_statement": "Given the hint: $\\frac{2a}{b}+\\frac{b}{c}\\ge 3\\sqrt[3]{\\frac{a^2b}{b^2c}}$, prove the inequality $ \\frac{a}{b}+\\frac{b}{c}+\\frac{c}{a}\\geq\\frac{a+b+c}{\\sqrt[3]{abc}} $ using the method of no [

## FundamentalSymmetrySpace
Regex: `krein.?space|pre.?krein|fundamental.?symmetry|admissible.?involution|indefinite.?inner.?product`

- Mathlib: 0 matching line(s).
- baseline382: 0 matching line(s).
- compfiles: 0 matching line(s).
- ProofNet: 0 matching line(s).
- miniF2F: 0 matching line(s).
- Workbook+Plus: 0 matching line(s).

## FuzzyEntropy
Regex: `fuzzy.?entropy|fuzziness.?measure|de.?luca.?termini`

- Mathlib: 0 matching line(s).
- baseline382: 0 matching line(s).
- compfiles: 0 matching line(s).
- ProofNet: 0 matching line(s).
- miniF2F: 0 matching line(s).
- Workbook+Plus: 0 matching line(s).

## FuzzySimilarityMeasure
Regex: `fuzzy.?similarity|similarity.?measure|fuzzy.?resemblance`

- Mathlib: 0 matching line(s).
- baseline382: 0 matching line(s).
- compfiles: 0 matching line(s).
- ProofNet: 0 matching line(s).
- miniF2F: 0 matching line(s).
- Workbook+Plus: 0 matching line(s).

## GeneralizedDeviationMeasure
Regex: `generalized.?deviation|deviation.?measure|rockafellar.?deviation`

- Mathlib: 0 matching line(s).
- baseline382: 0 matching line(s).
- compfiles: 0 matching line(s).
- ProofNet: 0 matching line(s).
- miniF2F: 0 matching line(s).
- Workbook+Plus: 0 matching line(s).

## InformationFlowClassification
Regex: `infomorphism|information.?flow.?classification|chu.?space|barwise.?seligman`

- Mathlib: 0 matching line(s).
- baseline382: 0 matching line(s).
- compfiles: 0 matching line(s).
- ProofNet: 0 matching line(s).
- miniF2F: 0 matching line(s).
- Workbook+Plus: 0 matching line(s).

## KrepsMenuPreference
Regex: `kreps|menu.?preference|preference.?flexibility`

- Mathlib: 0 matching line(s).
- baseline382: 0 matching line(s).
- compfiles: 0 matching line(s).
- ProofNet: 0 matching line(s).
- miniF2F: 0 matching line(s).
- Workbook+Plus: 0 matching line(s).

## LabelledValuationAlgebra
Regex: `valuation.?algebra|labelled.?valuation|labeled.?valuation|shenoy`

- Mathlib: 0 matching line(s).
- baseline382: 0 matching line(s).
- compfiles: 0 matching line(s).
- ProofNet: 0 matching line(s).
- miniF2F: 0 matching line(s).
- Workbook+Plus: 0 matching line(s).

## ModalTransitionSystem
Regex: `modal.?transition.?system|modal.?refinement|may.?must.?transition`

- Mathlib: 0 matching line(s).
- baseline382: 0 matching line(s).
- compfiles: 0 matching line(s).
- ProofNet: 0 matching line(s).
- miniF2F: 0 matching line(s).
- Workbook+Plus: 0 matching line(s).

## Preclone
Regex: `preclone|pre.?clone`

- Mathlib: 0 matching line(s).
- baseline382: 0 matching line(s).
- compfiles: 0 matching line(s).
- ProofNet: 0 matching line(s).
- miniF2F: 0 matching line(s).
- Workbook+Plus: 0 matching line(s).

## RatzOrthogonalitySpace
Regex: `r[aä]tz.?orthogonality|thalesian|orthogonality.?space`

- Mathlib: 0 matching line(s).
- baseline382: 1 matching line(s). Samples: lean-math-proofs-batch08/LeanMathProofs/Batch04/OrthogonalitySpace.lean:3:Orthogonality space (symmetric irreflexive). Derive triple-complement equality,
- compfiles: 0 matching line(s).
- ProofNet: 0 matching line(s).
- miniF2F: 0 matching line(s).
- Workbook+Plus: 0 matching line(s).

## ScottInformationSystem
Regex: `scott.?information.?system|information.?system|entailment.?consistency`

- Mathlib: 0 matching line(s).
- baseline382: 0 matching line(s).
- compfiles: 0 matching line(s).
- ProofNet: 0 matching line(s).
- miniF2F: 0 matching line(s).
- Workbook+Plus: 0 matching line(s).

## SpanierQuasiTopology
Regex: `spanier.?quasi|quasi.?topological.?space|quasi.?topology|quasi.?space|compact.?hausdorff.?probe`

- Mathlib: 0 matching line(s).
- baseline382: 0 matching line(s).
- compfiles: 0 matching line(s).
- ProofNet: 0 matching line(s).
- miniF2F: 0 matching line(s).
- Workbook+Plus: 0 matching line(s).

## WeaklyDistanceRegularDigraph
Regex: `distance.?regular.?digraph|weakly.?distance.?regular|digraph.?intersection.?number`

- Mathlib: 0 matching line(s).
- baseline382: 0 matching line(s).
- compfiles: 0 matching line(s).
- ProofNet: 0 matching line(s).
- miniF2F: 0 matching line(s).
- Workbook+Plus: 0 matching line(s).

### Additional narrower F-norm term screen
- Mathlib
Mathlib/MeasureTheory/Integral/Bochner/L1.lean:303 (incidental hit; source excerpt omitted)
- LeanMathProofs
- lean_workbook.json
Broad patterns: fundamentalCone.normAtPlace is unrelated to cone-valued norm; Shafer-Fink inequalities unrelated to Dempster–Shafer masses; broad f.?norm matches of_norm and normSq etc; earlier orthogonality is symmetric/irreflexive and excludes the zero-related law.

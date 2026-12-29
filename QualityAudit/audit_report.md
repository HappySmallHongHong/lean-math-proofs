# Historical semantic quality observations / 历史语义审查

The review was performed on the exact earlier source snapshot. Paths and namespace references are migrated for the current numeric layout; no fresh semantic sample review is implied. [Current strict verification](../Verification/README.md). The checked auxiliary observation is outside both main and correction counts.

# Retrospective semantic audit — Batches 01–24

**Status:** independent bounded review, not a new release or a complete semantic certification. The exact archive audited was `Batch24_1402Modules_PENDING_WHOLE_CI.zip`, SHA-256 `afbcba75ba70242477a35d4acc85b64052e4de53a19d408e1591363daa7393a8`. At the time of the review, B24 aggregate CI was pending and the local compiler was unavailable. No existing proof bytes were modified. The later [auxiliary verification](../Verification/README.md) and [B24 hosted verification](https://github.com/HappySmallHongHong/lean-math-proofs/actions/runs/52119984957) establish separate machine-check results; all audit sampling limitations remain.

## Findings

- All **1,402/1,402** main source file hashes match the catalogue, plus 60 standalone errata files inventoried. The nested-comment-stripped lexical scan found no main-file tokens `sorry`, `admit`, `native_decide`, or `axiom`; no direct `(h : False)` argument. This is not a replacement for elaboration, #print axioms auditing, or logical consistency analysis.
- Lexical triage: 415 division signals, 130 square-root/log/real-power signals, 342 arrow-bearing hypotheses, 35 geometry signals, and 574 files with witness/model-like declaration names. These signals overlap, are incomplete heuristics, and neither establish a defect nor certify a witness. See CSV for per-file provenance and source hash.
- Nine files have a lexical `: False :=` conclusion; direct inspection or prior source records show intended arithmetic/puzzle impossibility, an excluded geometric/combinatorial pattern, an auxiliary impossibility lemma, or an already disclosed source conflict. Do not classify these as malformed proofs. `Hamilton2022Q4` is an impossible mean/median/range instance; `Euclid2015Q8a` and `CourcelleQuasiTree` are auxiliary impossibility arguments. Other examples are in the sample below.
- All inventoried files have a first namespace; one first namespace is shared: `MengerStudy` in B02 `MengerRankTwo` and B05 `MengerMinMetric`. They concern different mathematical structures and their declarations are distinct. This is a naming warning, not an observed collision; the baseline had compiled previously.
- Stratified 30-module inspection flagged **one concrete source-originated vacuity**, COMC2009B3c. No other concrete source-to-formal claim mismatch established in this bounded sample. Existing source corrections are not new discoveries. Sample assessment uses exact checked code, catalogue formal targets and source records, with direct primary-source spot checks (COMC2009 official exam and solutions, Euclid2021Q3c, Fermat2020Q25, CausalSite and SynapticAlgebra) and previous independent source checks of B23/B24; not all 30 original PDFs were independently re-fetched during this audit. The Hypatia2007 source link could not be reopened on this pass.
- Eight independently run exact Python finite/model/mutation tests passed, including positive and negative cases. The Python check is auxiliary evidence only. Neither it nor the lexical scan establishes Lean theorem semantics globally.

## New finding: source hypotheses have no model (COMC2009B3c)

Primary exam: [CMS COMC 2009, p.4, B3(c)](https://w7.cms.math.ca/Competitions/COMC/examarchive/comc2009-exam-en.pdf#page=4). Official solutions: [p.14](https://w7.cms.math.ca/Competitions/COMC/examarchive/comc2009-official-solutions-en.pdf#page=14). Exact file `LeanMathProofs/Range1151_1200/N1176.lean` formalizes the supplied real-function assumptions and the no-fixed-point conclusion. The published proof derives a contradiction assuming a fixed point; it does not derive nonexistence of the pair of functions. This is **not a counterexample to the official theorem or a Lean bug**. In fact, the hypotheses themselves are impossible, a stronger observation.

**Independent natural-language proof** (subsequently formalized and checked; see verification record): Suppose total functions p,q:ℝ→ℝ satisfy p(q(x))=q(p(x)) and 2(q(p(x)))⁴+2=p(x)⁴+p(x)³ for every real x. Set x₀=0, xₙ₊₁=q(xₙ), tₙ=p(xₙ). Commutation gives tₙ₊₁=q(tₙ). Thus for every natural n,

    2tₙ₊₁⁴+2=tₙ⁴+tₙ³.

If |tₙ|<1, then tₙ⁴<1 and tₙ³≤|tₙ|³<1; hence the right side is less than 2, although the left side is at least 2. Thus |tₙ|≥1. If tₙ≥1, multiplication of 1≤tₙ by the nonnegative tₙ³ gives tₙ³≤tₙ⁴. If tₙ≤−1, tₙ³≤0≤tₙ⁴. In either case 2tₙ₊₁⁴+2≤2tₙ⁴, hence tₙ₊₁⁴+1≤tₙ⁴. Induction on n gives tₙ⁴+n≤t₀⁴: base case equality; successor uses tₙ₊₁⁴+1≤tₙ⁴ plus the induction hypothesis. Since tₙ⁴≥0, n≤t₀⁴ for every n. The Archimedean property of ℝ provides a natural n>t₀⁴, contradiction. Therefore no such pair p,q exists.

An independent reviewer checked the original source and this argument. Recommendation: preserve original faithful theorem, mark source-originated vacuity in catalogue or subsequent review note, record the separately checked stronger no-model proof, and do not present the original as a substantive feasible fixed-point dynamical system. As a mutation test, replacing +2 with +0 allows p=q=constant zero and gives a fixed point, demonstrating sensitivity to the source equation. The mutation test was performed independently in Python; the natural-language proof was subsequently independently formalized and strict-checked (see VERIFICATION.md).

## Repeatable prospective lightweight semantic gate

1. Lock original bytes, parse statement and conclusion separately, record exact source page/equation, state whether full theorem, local consequence or model. No globally novel assertion from a bounded search.
2. Check type/domain and quantifiers; in particular Nat truncated subtraction, division/log/sqrt totalization, strict/non-strict bounds, choice of normalization, and finite sampling versus probability statements.
3. For central conditional theorems construct one nontrivial feasible model where reasonable. If impossible by intention, tag as impossibility, local contradiction or source-originated vacuity; do not silently rewrite source assumptions. When a witness is unimplemented, label as natural argument only.
4. Use one small independent exact witness/test or targeted mutation for high-risk targets where feasible; test alternatives on a separate file, with no source modification. A mutated statement may be genuinely true; failure to find a counterexample is inconclusive.
5. Check theorem-to-source scope and assumptions against the actual source and cite corrections separately. Re-run strict Lean, #print axioms, inventory and full aggregate when available. Publish exact verification state, not an implied semantic certification.

Methodological inspiration: Anthropic's [Tools for a golden library](https://www.anthropic.com/research/tools-for-a-golden-library), discussion of semantic drift/vacuity and independent checks. The present audit is much narrower and does not use or reproduce their evaluation suite.

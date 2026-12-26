# Local prior-art screen

Baseline: pre-integration 802 Lean modules, Batch15 restored previous source tree; exclude newly staged Batch15. Pinned mathlib sources; full Workbook+Plus, fixed compfiles, ProofNet, miniF2F. Regex aliases are bounded checks, not semantic equivalence oracle.

Workbook entry count 140214; SHA256 `577430f83caf094f1d9b99c9a3d18d92130fa21e74939d1b528b39c1927a7b0c`.

## ShorrocksMobilityIndex

`shorrocks|mobility.?index|perfect.?mobility`

- baseline: 0 matching lines.
- mathlib: 0 matching lines.
- compfiles: 0 matching lines.
- proofnet: 0 matching lines.
- minif2f: 0 matching lines.
- Workbook/Plus: 0 matching entries; indices [].

## SpectralSegregation

`spectral.?segregation|echenique.?fryer`

- baseline: 0 matching lines.
- mathlib: 0 matching lines.
- compfiles: 0 matching lines.
- proofnet: 0 matching lines.
- minif2f: 0 matching lines.
- Workbook/Plus: 0 matching entries; indices [].

## AdditiveFuzzyPreference

`additive.?fuzzy.?preference|fuzzy.?preference.?structure|indifference.?generator`

- baseline: 0 matching lines.
- mathlib: 0 matching lines.
- compfiles: 0 matching lines.
- proofnet: 0 matching lines.
- minif2f: 0 matching lines.
- Workbook/Plus: 0 matching entries; indices [].

## IFSInclusionMeasure

`ifs.?inclusion|intuitionistic.?fuzzy.?inclusion|inclusion.?measure.?of.?intuitionistic|atanassov`

- baseline: 0 matching lines.
- mathlib: 0 matching lines.
- compfiles: 0 matching lines.
- proofnet: 0 matching lines.
- minif2f: 0 matching lines.
- Workbook/Plus: 0 matching entries; indices [].

## EqualSacrificeTaxation

`equal.?sacrifice|constrained.?equal.?loss|stovall`

- baseline: 0 matching lines.
- mathlib: 0 matching lines.
- compfiles: 0 matching lines.
- proofnet: 0 matching lines.
- minif2f: 0 matching lines.
- Workbook/Plus: 0 matching entries; indices [].

## HirschIndexAxioms

`hirsch.?index|h.?index.?axiom|woeginger`

- baseline: 2 matching lines.
  - lean-math-proofs-batch15/LeanMathProofs/Batch13/MaximumCitationIndex.lean:3:/-! Woeginger, An axiomatic characterization of the Hirsch-index,
  - lean-math-proofs-batch15/LeanMathProofs/Batch13/MaximumCitationIndex.lean:6:https://sci2s.ugr.es/sites/default/files/files/TematicWebSites/hindex/Woeginger2008.pdf#page=4
- mathlib: 0 matching lines.
- compfiles: 3 matching lines.
  - lean60_batch02_geometry_screen/compfiles/Compfiles/Imo2000P3.lean:64:/-- Gerhard Woeginger's potential function: the sum of the distances of the fleas from
  - lean60_batch02_geometry_screen/compfiles/Compfiles/Imo2000P3.lean:261:/-- One step of Woeginger's strategy: move the leftmost flea over the rightmost flea.
  - lean60_batch02_geometry_screen/compfiles/Compfiles/Imo2000P3.lean:417:/-- Sufficiency: if `1 / (n - 1) ≤ lam`, then Woeginger's strategy (first move the
- proofnet: 0 matching lines.
- minif2f: 0 matching lines.
- Workbook/Plus: 0 matching entries; indices [].

## TwoPointGConvexSpace

`g.?convex.?space|generalized.?convex.?space|g.?convexity|park.?kim`

- baseline: 1 matching lines.
  - lean-math-proofs-batch15/LeanMathProofs/Batch04/RenTwoWeightLogConvex.lean:8:/-! Ren, Ighachane, Huy, Benchiheb (2026), A new class of log-convexity
- mathlib: 2 matching lines.
  - lean-math-proofs-batch15/.lake/packages/mathlib/Mathlib/Analysis/SpecialFunctions/Gamma/BohrMollerup.lean:50:/-- Log-convexity of the Gamma function on the positive reals (stated in multiplicative form),
  - lean-math-proofs-batch15/.lake/packages/mathlib/Mathlib/Analysis/SpecialFunctions/Gamma/BohrMollerup.lean:326:  -- log-convexity to avoid unnecessary imports.
- compfiles: 0 matching lines.
- proofnet: 0 matching lines.
- minif2f: 0 matching lines.
- Workbook/Plus: 2 matching entries; indices [44892, 123544].

## ConditionalPossibility

`conditional.?possibility|possibility.?conditioning|least.?specific.?conditional`

- baseline: 0 matching lines.
- mathlib: 0 matching lines.
- compfiles: 0 matching lines.
- proofnet: 0 matching lines.
- minif2f: 0 matching lines.
- Workbook/Plus: 0 matching entries; indices [].

## SolidarityValueAxioms

`solidarity.?value|nowak.?radzik|average.?null.?player`

- baseline: 0 matching lines.
- mathlib: 0 matching lines.
- compfiles: 0 matching lines.
- proofnet: 0 matching lines.
- minif2f: 0 matching lines.
- Workbook/Plus: 0 matching entries; indices [].

## EqualQuantileAllocation

`equal.?quantile|coordinality|satiation.?cap`

- baseline: 0 matching lines.
- mathlib: 0 matching lines.
- compfiles: 0 matching lines.
- proofnet: 0 matching lines.
- minif2f: 0 matching lines.
- Workbook/Plus: 0 matching entries; indices [].

## LuceChoiceAxiom

`luce.?choice|luce.?axiom|luce.?representation|plackett.?luce|bradley.?terry`

- baseline: 0 matching lines.
- mathlib: 0 matching lines.
- compfiles: 0 matching lines.
- proofnet: 0 matching lines.
- minif2f: 0 matching lines.
- Workbook/Plus: 0 matching entries; indices [].

## AumannSerranoCARARiskiness

`aumann.?serrano|riskiness.?index|cara.?riskiness`

- baseline: 0 matching lines.
- mathlib: 0 matching lines.
- compfiles: 0 matching lines.
- proofnet: 0 matching lines.
- minif2f: 0 matching lines.
- Workbook/Plus: 0 matching entries; indices [].


Inspected false positives: Workbook 44892 and 123544 are the same Jensen inequality on positive real powers, not a G-convex-space declaration; mathlib and baseline hits are ordinary log-convexity. The Hirsch-index author hits in compfiles are the IMO2000P3 fleas argument, and previous MaximumCitationIndex formalizes different Thm4.3 (A1/A2/C, maximum score), not Thm4.1 (A1/B/D0, Hirsch score).

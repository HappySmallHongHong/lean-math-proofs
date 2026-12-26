# Replacement: Crux Mathematicorum Problem 5169
Tatsunori Irie, Crux Mathematicorum, Vol. 52(7), September 2026, p.346, [publisher PDF page 33](https://cms.math.ca/wp-content/uploads/2026/09/Wholeissue_52_7_2.pdf#page=33).

Complete question: For n≥3 and real x_i∈[0,1], find the maximum of (Σx_i)/n + √(Σ x_i(1−x_i)). The maximum is (1+√(n+1))/2. The Lean theorem proves both the global upper bound for every admissible tuple and existence of an attaining tuple, with all x_i=(1+1/√(n+1))/2. It uses Cauchy–Schwarz to bound the squared sum, a second elementary weighted square inequality, and exact evaluation of the witness. The source formula was checked against the rendered official PDF.

## Public exact-statement screen, 2026-12-26
- Current project checkout and exact module/source title check; 392 statement windows scanned.
- Mathlib 158102 windows, miniF2F 507, ProofNet 2799, compfiles 6021: zero matching mathematical fingerprints.
- Full canonical Lean Workbook + Plus JSON: 140214 records. Three broad regex candidates (Workbook 840 and Plus 38744 on a product of rational factors, Plus 37234 on a floor/square sequence) are unrelated. No exact problem found. Script and raw outputs included.
- Web/Trough/ATLAS queries:
  - `"Crux" "5169" "maximum" "2026" Irie Lean GitHub`
  - `site:github.com Lean "x i * (1 - x i)" "sqrt" "maximum" "Irie"`
  - `site:trough.jackmccarthy.org/roadmap/atlas "x_i(1-x_i)" "maximum" "sqrt" "sum"`
  - `site:github.com/facebookresearch/atlas-lean "Irie" "5169"`
  - Results were unrelated or general convex optimization references; no corresponding exact public Lean statement, including wanted statements, located in this bounded query. Not a claim of definitive worldwide novelty.
- This is a journal problem column (not a contest), and an independent machine-checked exercise, not a journal submission.

## Verification
Lean 4.19.0 / mathlib v4.19.0; strict warning-as-error compilation; standard axiom dependencies only. See VERIFICATION.txt and Crux5169.log.

# Three supplementary Crux journal mathematics proofs

| File | Original publication | Complete formal result |
|---|---|---|
| Crux5168.lean | Mihaela Berindeanu, Crux Mathematicorum 52(7), September 2026, p.346, Problem 5168, [official PDF p.33](https://cms.math.ca/wp-content/uploads/2026/09/Wholeissue_52_7_2.pdf#page=33) | All real functions satisfying (1/2)f(2xy−1)+f(x)f(y)=4xy−1 are exactly f(x)=−2x². Derive f(0)=0, f(±1)=−2, normalize g=−f/2, prove evenness, multiplicativity and shift identity, solve all real x including 0, verify converse. |
| Crux5177.lean | Nguyen Van Huyen, Crux Mathematicorum 52(8), October 2026, p.401, Problem 5177, [official PDF p.41](https://cms.math.ca/wp-content/uploads/2026/10/Wholeissue_52_8.pdf#page=41) | For n≥2 and nonnegative pairs of sequences, 2^n∏(a_i²−a_ib_i+b_i²)≥∏(a_i²+b_i²)+(2^n−1)∏(a_i−b_i)². Index 0…n−1 rather than 1…n; all finite nonnegative arrays extend by zeros to the total nonnegative sequence type used here. Proof inducts on product length with X_i=a_i²+b_i² and Y_i=(a_i−b_i)². |
| CruxMA389.lean | Crux Mathematicorum 52(8), October 2026, p.366, MathemAttic MA389, [official PDF p.6](https://cms.math.ca/wp-content/uploads/2026/10/Wholeissue_52_8.pdf#page=6) | All ordered pairs n, reversed decimal digit value m, n≠m, n+m and n−m divisible by 7: (168,861),(259,952),(700,7),(770,77),(861,168),(952,259). n is a three-digit positive integer; leading zeros after reversal have their ordinary numeric interpretation and subtraction is in ℤ. Ordinary Lean kernel `decide` certifies the complete finite domain Fin 1000, without native code trust. |

These are the general journal problem sections, not contest problems or Olympiad Corner. The formulae were verified against the publisher PDFs, including rendered pages for 5168 and 5177. This work is a private formalization exercise, not a submission to the journal; the publication states that it is educational, not a research journal.

## Novelty screening (2026-12-26)
- Prior public project checkout (337 theorem/lemma windows), Mathlib 4.19.0 (158102), miniF2F (507), ProofNet (2799), compfiles (6021), full Lean Workbook + Plus (140214). No exact statement found. Three unrelated Workbook candidates for 5177 are fixed three-variable cyclic inequalities, not the arbitrary-length two-sequence product theorem. Raw output and script included.
- Trough/ATLAS and GitHub bounded web queries:
  - `"Crux" "5168" "f(2xy" Lean ATLAS Trough GitHub`
  - `"Crux" "5177" "2n" "aibi" Lean formalized GitHub ATLAS Trough`
  - `"Crux" "MA389" "reversing" "divisible by 7" Lean GitHub ATLAS Trough`
  - `site:trough.jackmccarthy.org/roadmap/atlas ("Crux" "5168" OR "5177" OR "MA389")`
  - `site:github.com/facebookresearch/atlas-lean "2 * x * y - 1" "4 * x * y - 1"`
  - `site:trough.jackmccarthy.org/roadmap/atlas "functional equations" "f(2xy-1)"`
  - `site:trough.jackmccarthy.org/roadmap/atlas "a_i^2-a_ib_i+b_i^2" "product"`
  - `site:github.com/deicyde/atlas-lean "reversing" "three-digit" "divisible by 7"`
  - Checked [Trough ATLAS digit-properties page](https://trough.jackmccarthy.org/roadmap/atlas/algebra-number-theory/number-theory/part-01/digits-numeration/digit-properties/index.html); search for 861 yielded no matching text; related indexed items concerned digit products or other general properties, not the fixed MA389 classification.
  - No exact matches found. This bounded search is not a claim of worldwide novelty, nor a complete local ATLAS clone scan.

## Verification
All files separately compile with `lake env lean -DwarningAsError=true` on Lean 4.19.0/mathlib v4.19.0. See VERIFICATION.txt and individual logs. No sorry/native_decide/user axioms.

# Christensen–Crane, causal sites: missing nonemptiness

Source: J. Daniel Christensen and Louis Crane, *Causal Sites as Quantum Geometry*, arXiv **gr-qc/0410104v2 (2005-09-28)**, pp. 4–5, Def2.2 Axiom9, Def2.4/2.5, Prop2.6(1), Ex2.8, [inspected public version](https://arxiv.org/pdf/gr-qc/0410104v2#page=4). Journal version J. Math. Phys. 46, 122502 (2005), DOI 10.1063/1.2138043, not separately inspected. The formalizer and independent reviewer visually checked the relevant page.

Axiom 9 places nonemptiness only on endpoints (A,C), not on intermediate (D). By Proposition 2.6 the empty region precedes and follows every region. Thus if (A ≺ C), the empty region always qualifies as the intermediate in the literal antecedent. But Definition 2.5 requires completion to be encountered by a nonempty internal member of a refined causal path. In Example 2.8, take the powerset of the two-element chain (0<1), (A={0},C={1}). The literal antecedent holds for (D=∅); no nonempty region lies strictly between the endpoints. The direct path (no internal member, length 1) cannot be refined to a causal path having a nonempty intermediate. Hence the advertised Example 2.8 fails Axiom 9 as literally printed.

Proposed local repair: require (D ≠ ∅) in Axiom 9. The full corrected powerset construction is proved for **an arbitrary partially ordered carrier**, using completion equal to the set of points strictly between all elements of the endpoint regions. An already nonempty path lies within this completion; the empty path can be refined by inserting the given nonempty intermediate. The abstract causal path encoding stores the transitive endpoint relations and pairwise chronology, which follow from the nonempty chain axioms in the source. The model also validates all other listed axioms, including cutting. Does not claim to repair every example or all subsequent theorems.

Lean main module [CausalSite.lean](../LeanMathProofs/Batch09/CausalSite.lean):
- `literalTrigger`, `noLiteralCompletion` establish the two-point counterexample.
- `model` establishes the arbitrary-poset powerset model with repaired A9.
- `cutFixed`, `cutMono` derive Proposition 2.6 cutting laws.

This is an independent observation; no matching official correction surfaced in bounded public searches. No author or publisher agreement is implied.

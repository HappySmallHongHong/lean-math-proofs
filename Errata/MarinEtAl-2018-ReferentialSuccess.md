# Marín, Rivas-Gervilla, Sánchez and Yager: missing equivariance

Source: *Specificity Measures and Referential Success*, **author accepted manuscript**, pp. 5–7, Properties 2.4–2.6 and Proposition 3.1, [repository manuscript](https://digibug.ugr.es/bitstream/handle/10481/109204/specificityMeasuresandReferentialSuccess.pdf?isAllowed=y&sequence=1#page=5). IEEE Transactions on Fuzzy Systems 26(2), 859–868 (2018), DOI 10.1109/TFUZZ.2017.2694803. Inspected manuscript extracted definitions and proof; reviewer could not obtain screenshot, and final IEEE typeset version not separately inspected.

For two objects with membership grades (x,y ∈ [0,1]), define target scores (r_0=x(1-y)), (r_1=y^2(1-x)). Each lies in ([0,1]), equals 1 exactly when the target is the crisp singleton, vanishes when the target grade is zero, is increasing in the target's grade and decreasing in the other grade. These are exactly the three stated properties 2.4–2.6. But at (x=1/2,y=3/5), the first score is (1/5), the second (9/50); (3/5>1/2) while (9/50<1/5). Thus those properties alone do not imply Proposition 3.1, which compares scores for different target objects in a single distribution. The argument in the source uses interchange of target labels, which requires an additional equivariance hypothesis.

Local repair for two targets: require the score for target 1 after swapping grades to equal the original score for target 2. Under this assumption and the monotonicity axiom, comparing a distribution to its swapped distribution proves the desired ordering. No claim made here for all larger finite universes without corresponding general permutation invariance.

Lean main module [ReferentialSuccess.lean](../LeanMathProofs/Batch09/ReferentialSuccess.lean):
- `model` validates the three axioms and range.
- `rankFails` gives exact rational grade counterexample.
- `rankWithSym` proves the corrected two-target implication.

This is an independent observation; no matching official correction surfaced in bounded public searches. No author or publisher agreement is implied.

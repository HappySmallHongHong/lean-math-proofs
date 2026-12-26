# Irreducible matrices: the modulus bound need not be strict

**Source:** Federico Echenique and Roland G. Fryer Jr., *A Measure of Segregation Based on Social Interactions*, author-hosted [June 2006 manuscript PDF](https://eml.berkeley.edu/~fechenique/published/echenique-fryer-qje.pdf#page=32), p.32 Lemma 6(2), proof continues p.33. The title page identifies publication in *Quarterly Journal of Economics* 122(2) (2007), 441–485. We visually verified this manuscript's wording, not the final journal typeset version. A bounded author/title/lemma/erratum search on 2026-12-26 did not locate a formal correction. The correction is independent and limited to the inspected version.

The lemma's strict absolute spectral dominance assertion for every nonnegative irreducible matrix is false. Take the real two-by-two matrix with 0 diagonal and 1 off-diagonal. Its directed positive-entry graph is strongly connected (each vertex reaches the other in one step and itself in two). The all-ones vector has eigenvalue 1; the vector (1,−1) has eigenvalue −1. Thus the other eigenvalue has exactly the same modulus. This is a periodic irreducible matrix, not a reducible counterexample.

The correct general comparison is |σ|≤λ; strict modulus dominance requires the additional primitive hypothesis in the standard Perron–Frobenius theorem. We independently prove the weak conclusion directly under the positive Perron eigenvector premise: write Cy=λy with all y_i>0 and C_ij≥0, Cw=σw for a nonzero complex vector w. Let i maximize M=|w_i|/y_i, so M>0 and |w_j|≤My_j for all j. Then
|σ||w_i|=|Σ_j C_ij w_j|≤Σ_j C_ij|w_j|≤MΣ_j C_ij y_j=Mλy_i=λ|w_i|.
Dividing by |w_i|>0 gives the claimed inequality. This also implies that λ exceeds any distinct real eigenvalue, though not necessarily its modulus. We do not reprove all existence/uniqueness parts of Perron–Frobenius or the primitive strict theorem here.

The [Lean companion](EcheniqueFryerSpectralBound.lean) checks nonnegativity, irreducibility as positive-path connectivity, both eigenvector witnesses, exact equal modulus, and the finite arbitrary-dimensional weak modulus bound conditional on a positive eigenvector. This local correction does not establish that the article's segregation results or empirical conclusions fail.

中文：不可约非负矩阵可能具有周期性，±1的精确例子否定模严格支配。正确的普遍界为不严格不等式；本页限定作者公开稿，不断言最终期刊版的文字。

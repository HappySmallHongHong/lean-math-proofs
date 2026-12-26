# Local matrix definiteness correction: Marinescu–Monea–Opincariu–Stroe (2013)

Primary source: D. Ș. Marinescu, M. Monea, M. Opincariu and M. Stroe, *A unitary approach to some classical inequalities*, J. Math. Inequal. 7(2), 151–159, DOI [10.7153/jmi-07-14](https://doi.org/10.7153/jmi-07-14), [unnumbered lemma, printed p.157 / PDF p.7](https://files.ele-math.com/articles/jmi-07-14.pdf#page=7). Two independent visual inspections confirm the source states positive definiteness for arbitrary real a_i and n≥2. Exact title and DOI searches located no official corrigendum as of 2026-12-26.

For the stated symmetric matrix A, diagonal entries are n a_i² and off-diagonal entries −a_i a_j. If a coordinate a_k is zero then the k-th row/column is zero, so a nonzero coordinate unit vector has quadratic form zero. Thus the literal positive-definite statement fails, e.g. take n=2 and both a_i=0.

**Corrected theorem:** A is always positive semidefinite, and positive definite if and only if every a_i≠0. Writing y_i=a_i x_i,

```
xᵀ A x = (n+1) ∑ y_i² − (∑ y_i)² ≥ ∑ y_i² ≥0.
```

The inequality is Cauchy–Schwarz. If all a_i≠0 and x≠0, at least one y_i≠0, so the lower bound is positive. Conversely a zero coordinate yields the unit-vector counterexample. In the subsequent Hessian application the relevant reciprocal coordinates are nonzero because the original x coordinates are positive; the application is not invalidated by this correction.

[Lean companion](MarinescuMatrixDefiniteness.lean) encodes exactly the matrix entries and double sum, proves the identity, bound, semidefiniteness and iff, and refutes the unqualified claim. The Lean finite-size domain even includes smaller n, covering n≥2. [Strict verification](VERIFICATION.txt). Not a main-module count, no author contact or author-confirmed correction.

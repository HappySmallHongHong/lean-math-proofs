# Raţiu–Minculete (2020), Theorem 7, Eq. (27): endpoint exclusion
Primary source: Augusta Raţiu and Nicuşor Minculete, *About Aczél Inequality and Some Bounds for Several Statistical Indicators*, Mathematics 8(4) 574, [publisher](https://www.mdpi.com/2227-7390/8/4/574), [DOI](https://doi.org/10.3390/math8040574), Theorem 7 and Eq. (27). The issue concerns this displayed inequality only, rather than the whole paper. The publisher HTML identifies q, Q as the sample extrema, q' as minimum after deleting values equal to q, and Q' as maximum after deleting values equal to Q.

## Counterexample
For sample X=(1,2), q=1, Q=2, q'=2, Q'=1, mean μ=3/2 and population variance V=1/4. Both terms in the subtracted maximum of Eq. (27) equal 1/2. Thus its right-hand side is 1/4−1/2=−1/4, while V=1/4. All four extrema are defined. The proof incorrectly replaces Q−x_i by Q−Q' at observations x_i=Q, where the former equals zero. The analogous issue applies at x_i=q.

## Valid correction
Let nonnegative weights w_i sum to one (equal weights recover the sample convention). The exact identity
`(Q−μ)(μ−q)−V = Σ w_i(Q−x_i)(x_i−q)`
is the valid displayed conclusion of source Theorem 6. Replace only at non-endpoint observations:
`(Q−μ)(μ−q)−V ≥ max((q'−q) Σ_{x_i≠q} w_i(Q−x_i), (Q−Q') Σ_{x_i≠Q} w_i(x_i−q))`.
For each i, both original factors are nonnegative; when x_i=q the first replacement contributes zero, otherwise q'≤x_i. The second replacement is analogous with x_i=Q excluded. Add the pointwise inequalities with nonnegative weights, then take their maximum. This is a valid strengthening of the Bhatia–Davis bound when the corrected terms are positive and yields equality for the two-point counterexample.

Lean file `Aczel2020VarianceEndpointCorrection.lean` proves the explicit counterexample, the corrected weighted gap inequality, and the weighted gap identity for the usual central-moment variance. All three compile strictly with only standard axioms. This is an independent correction proposal, not an author's or journal's confirmed erratum, and is excluded from the 20 main module count. No submission/contact was made.

# Harmonic balancing: the mean is above the smaller input

**Source:** RamaKrishna Pasupuleti, *A K-R defect framework for classical inequalities: curvature recovery, uniqueness, stability, and applications to nonlinear boundary value problems*, Boundary Value Problems, article 148 (2026), [DOI 10.1186/s13661-026-02333-6](https://doi.org/10.1186/s13661-026-02333-6); [publisher HTML](https://link.springer.com/article/10.1186/s13661-026-02333-6), Theorem 2.3 and Remark 2.4. The complete indexed publisher HTML examined on 2026-12-26 contains the stated formulas in both rendered and TeX-accessibility forms. An older publisher snapshot says the manuscript was unedited; the more recent complete article HTML identifies volume 2026, article 148. We do not claim to have verified the downloadable final PDF (unavailable in this check). The observation is limited to the inspected publisher HTML version. No formal correction was located by DOI/erratum search.

The balancing weights B/(A+B), A/(A+B) for positive A,B do yield the harmonic mean H=2AB/(A+B). However, the displayed H≤min(A,B), with strict inequality for unequal inputs, is false. For A=1, B=2, H=4/3 while min=1. A later application (Theorem 3.3, following its displayed Hölder bound) repeats the invalid algebraic comparison; this note concerns the comparison, not the validity of the separately stated Hölder bound.

For A≤B, H−A=A(B−A)/(A+B) and B−H=B(B−A)/(A+B), both nonnegative, both positive if A<B. Interchanging A and B covers the other order. Thus min≤H≤max, strict at both ends for unequal positive inputs. The min is still the infimum of convex combinations of A and B, attained at the appropriate endpoint. The displayed suggestion of strict min<weighted value for every λ also fails at that endpoint.

The sharper, exact comparison for arbitrary weight λ is obtained by subtracting the balancing value: λA+(1−λ)B−H=(λ−B/(A+B))(A−B). Hence H≤λA+(1−λ)B iff the right-hand product is nonnegative. This provides the corrected direction for every λ∈[0,1] without falsely treating H as smaller than all mixtures.

The [Lean companion](PasupuletiHarmonicBalance.lean) proves the exact counterexample, balancing identity and interior weights, ordered bounds including strictness, weight comparison equivalence, lower bound for every admissible mixture, and endpoint identities. These are local mathematical verifications, not a claim about the entire article nor author-confirmed corrections.

中文：调和平均数严格位于两个不相等的正数之间，原网页所列的“严格小于最小数”不成立。平衡权重公式本身正确，修正比较不影响这一恒等式。此勘误限定已核对的出版商网页版。

# Gao–Hou Corollary 2.16: one implication fails

**Primary source:** Fugen Gao and Mengyu Hou, *A generalization of the weighted algebraic numerical radius on C-star-algebras*, Operators and Matrices 19(1), 2025, pp.31–48. [DOI 10.7153/oam-2025-19-03](https://doi.org/10.7153/oam-2025-19-03). [Publisher PDF p.39 (PDF page 9)](https://files.ele-math.com/articles/oam-19-03.pdf#page=9). The displayed biconditional and absolute value signs were checked visually against the actual publisher PDF, not inferred from OCR.

Let N be a self-adjoint norm on a complex unital C-star-algebra, λ>0, and s,t∈[0,λ] (the parameter range of Definition 2.1). Define F(s)=sup over unit complex z of N(s z x+(λ−s) conj(z) x*), equivalent to the paper's angular definition. Corollary 2.16 states that F(s)≤F(t) if and only if |s−λ/2|≤|t−λ/2|.

## Exact counterexample

Use the C-star-algebra ℂ, ordinary complex norm N, x=0, λ=2, s=0, t=1. The norm N is self-adjoint, all weight pairs nonnegative with sum two, and both radii equal zero. The radius inequality thus holds, but distance ordering fails because |0−1|=1>0=|1−1|.

The issue is not peculiar to zero: by Proposition 2.6(ii) of the same paper, any nonzero self-adjoint x has radius (s+t)N(x) independent of the split of a fixed sum; e.g. x=1 in ℂ. This is additional mathematical explanation, not a separate formal claim in the companion.

## Corrected scope

The implication from |s−λ/2|≤|t−λ/2| to F(s)≤F(t) is valid. Theorem 2.15 of the same paper correctly proves F convex, continuous and symmetric on [0,λ]. Under the assumed distance ordering, s is on the closed interval with endpoints t and λ−t. The endpoints have equal function values by symmetry, so convexity gives the desired inequality. The converse does not follow from non-strict monotonicity; it would require, for example, strict radial monotonicity (not established by Theorem 2.15).

Formal verification: the standalone companion proves the concrete failure for the source radius in ℂ at x=0, plus the corrected direction for every convex symmetric F on the interval. These assumptions are independently proved for the weighted radius in main module GaoHouRadiusParameterExtrema (definitions use the identical unit-circle parametrization). The corrected direction is an immediate application of that verified structural result.

Checked publisher issue and article listings and targeted online queries on 2026-12-27: full title + corrigendum, DOI + “erratum correction corollary 2.16”, author names + “Corollary 2.16 numerical radius correction”; no formal publisher correction located in these bounded checks. This note is an independent verification, not an official correction or a claim that the full article is erroneous.

## 中文摘要

原刊第39页推论2.16将“距离中点更近”与“权数值半径不大于另一半径”写成了充要条件。取复数代数、通常模长、x=0、λ=2、s=0、t=1，两个半径都等于0，但两个距离分别为1与0；因此由半径的不等式推得距离不等式的方向不成立。正确的单向结论由定理2.15的凸性和对称性严格导出。此勘误不计入新增主定理数量，没有联系作者，也不宣称已有官方勘误。

[Strict Lean companion](GaoHouRadiusDistanceErratum.lean).

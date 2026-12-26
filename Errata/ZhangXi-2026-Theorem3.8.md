# Zhang–Xi (2026), Theorem 3.8: correction of a necessary condition / 定理 3.8 的必要条件更正

**Source / 文献:** Tao Zhang and Bo-Yan Xi, *On the Schur m-Power Convexity of the Generalized Invariant Contra-Harmonic Means*, Journal of Inequalities and Mathematical Analysis 2(1), 66–71 (2026), [DOI 10.63286/jima.042](https://doi.org/10.63286/jima.042), [official PDF p.70, Theorem 3.8, Eq.(3.2)](https://inequalmath.com/index.php/pub/article/download/42/72/542#page=5). The [journal article page](https://inequalmath.com/index.php/pub/article/view/42?articlesBySimilarityPage=1) records publication on 1 April 2026. Checked 26 December 2026: the currently accessible publisher PDF retains the statement; searches for the DOI/title with correction, erratum and corrigendum did not locate a published correction. This is a bounded search, not a claim that no correction exists.

## Published claim / 原文主张

For real p<q and positive a,b, put G=√(ab). The published theorem asserts that G^(q−p)(a^p+b^p) ≥ (respectively ≤) a^q+b^q universally in a,b if and only if p+q≤0 (respectively ≥0) **and** p≤0 (respectively ≥0). The greater-than direction is correct, since p≤0 is redundant there. The extra necessary condition p≥0 in the reverse direction is false.

## Exact counterexample / 精确反例

Choose p=−1, q=2. For every a,b>0,

G³(a⁻¹+b⁻¹) = √(ab)(a+b) ≤ (a+b)²/2 ≤ a²+b².

The first inequality follows from AM–GM; the second from (a−b)²≥0. Thus the ≤ inequality holds for **all** positive a,b although p=−1<0. This refutes the claimed necessity, not the inequality itself or the rest of the paper.

取 p=−1、q=2。对任意 a,b>0，上述不等式恒成立，但 p<0，所以原文反向不等式所宣称的额外必要条件 p≥0 不成立。这不是挑选某一对 a,b 的数值实验，而是对所有正数的严格反证。

## Corrected theorem / 正确结论

For p<q:
- G^(q−p)(a^p+b^p) ≥ a^q+b^q for all positive a,b **iff p+q≤0**.
- G^(q−p)(a^p+b^p) ≤ a^q+b^q for all positive a,b **iff p+q≥0**.

For proof, write a=exp(u+v), b=exp(u−v). Then G=exp(u); both sides have the common positive factor 2exp(qu). The two comparisons reduce to cosh(pv) versus cosh(qv). As cosh is even and strictly increasing on nonnegative arguments, these comparisons hold for every v iff |p|≥|q| (respectively |p|≤|q|); necessity follows by taking v=1. Since p<q, q²−p²=(q−p)(p+q), giving the corrected equivalences.

令 a=e^(u+v), b=e^(u−v)，约去公因子 2e^(qu)>0 后，只需比较 cosh(pv) 与 cosh(qv)。利用双曲余弦的偶性和在非负半轴上的严格递增性，充分性随即得到；必要性取 v=1。再利用 p<q 及平方差分解，得到仅由 p+q 符号决定的两个充要条件。

## Formal verification / 形式化验证

Previously verified source: [Batch05/ZhangXiGeometricMeanPowerCriterion.lean](../LeanMathProofs/Batch05/ZhangXiGeometricMeanPowerCriterion.lean). The declarations are `original_direction`, `solution`, `corrected_reverse`, and `counterexample_to_printed_extra_condition`. All passed strict Lean 4.19 with mathlib at c44e0c8ee63ca166450922a373c7409c5d26b00b using `lake env lean -DwarningAsError=true`; the axiom reports showed only standard propext, Classical.choice and Quot.sound. No sorry/native_decide or new axiom. This is an independently checked correction note, not an official journal erratum and not an additional new theorem module in the batch count.

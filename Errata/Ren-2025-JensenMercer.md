# Ren–Ighachane–Sababheh (2025): two printed reverse bounds / 两处反向估计勘误

**Type:** mathematical formula errors, compatible with the adjacent valid midpoint arguments after two local corrections. Independent observations, not official author- or publisher-issued corrections.

**Source:** Yonghui Ren, Mohamed Amine Ighachane, Mohammad Sababheh, *Jensen's inequality for MΨ-convex functions with applications*, Mathematical Inequalities & Applications 28(4), 587–607 (2025), [DOI 10.7153/mia-2025-28-36](https://doi.org/10.7153/mia-2025-28-36). See [p.592, Theorem 5, Eq. (13)](https://files.ele-math.com/articles/mia-28-36.pdf#page=6) and [p.595, Theorem 8, Eq. (20)](https://files.ele-math.com/articles/mia-28-36.pdf#page=9). Independently examined the publisher's typeset pages; a bounded title/DOI search for erratum, corrigendum or correction on December 26, 2026 did not locate a separate official revision.

## Reduction to ordinary convexity / 坐标变换

Under the paper's continuous strictly monotone transform Ψ, on the interval between Ψ(h) and Ψ(H) set φ(t)=f(Ψ⁻¹(t)). The stipulated MΨ-convexity is ordinary convexity of φ there. Write l=min(Ψ(h),Ψ(H)), r=max(Ψ(h),Ψ(H)), xᵢ=Ψ(uᵢ), wᵢ=κᵢ and z=Σwᵢxᵢ. The finite weights are positive and sum to 1; our corrected results even allow nonnegative weights. The formal code expresses the conclusions directly in this equivalent transformed coordinate system, with endpoints l≤r. The identity Ψ case supplies exact counterexamples to the published conclusions.

## Theorem 5, Equation (13) / 定理5式(13)

Let A=Σwᵢφ(xᵢ), M=Σwᵢφ((z+xᵢ)/2), F=φ(z). The printed formula asserts A+2(A−M)≤F. Choose Ψ(t)=t, φ(t)=t², interval [0,2], x=(0,2), w=(1/2,1/2). Then z=1, A=2, M=5/4, F=1. The printed left side is 7/2>1, even though the assumptions are satisfied.

**Corrected:** A−2(A−M)≤F, equivalently 2M≤A+F. For every i the defining midpoint inequality gives 2φ((z+xᵢ)/2)≤φ(z)+φ(xᵢ). Multiply by wᵢ and sum, using Σwᵢ=1. The corrected inequality reverses for concave φ by negation. The corrected version also agrees with the adjacent Eq. (14) and the upper bound in Eq. (12).

中文：式(13) 中的加号应改为减号。原文假设均成立的反例给出 7/2≤1 的矛盾；由凸性的中点不等式乘以权重求和即可严格证明修正版，凹函数时方向反转。

## Theorem 8, Equation (20) / 定理8式(20)

Let C=φ(l)+φ(r)−A, z′=l+r−z, M′=Σwᵢφ(l+r−(z+xᵢ)/2), F′=φ(z′). The printed formula asserts C−F′≤2(C−2M′). Choose Ψ(t)=t, φ(t)=1 with the same interval, points and weights. Then C=F′=M′=1 and the printed inequality becomes 0≤−2.

**Corrected:** C−F′≤2(C−M′), equivalently 2M′≤C+F′. Define yᵢ=l+r−xᵢ, which lies in the same interval. The convex midpoint bound yields

    2M′ ≤ F′ + Σwᵢ φ(yᵢ).

For any x in [l,r], convexity gives φ(x)+φ(l+r−x)≤φ(l)+φ(r): express x and l+r−x as endpoint convex combinations whose coefficients are swapped (if l=r, equality). Multiply this inequality by the weights and sum to obtain Σwᵢφ(yᵢ)≤C. Combining the two bounds proves the correction. This matches the upper inequality in Eq. (19). The later proof's extra factor on the weighted midpoint expression does not follow from convexity.

中文：式(20) 括号内的第二个系数2应删除。常值凸函数已经构成反例；修正后由反射点的凸性端点估计和中点不等式得到。Lean 验证在任意有限指标集、全部非负归一化权重及任意凸函数的变换坐标下成立。

## Mechanically verified evidence

[RenJensenMercerCorrections.lean](RenJensenMercerCorrections.lean) includes `eq13_counterexample`, `eq20_counterexample`, `corrected_eq13`, `corrected_eq13_concave` and `corrected_eq20`. Counterexample hypotheses, arithmetic and failures are checked, as are the general finite weighted corrections. All five reports strictly compile under Lean 4.19.0 / Mathlib c44e0c8ee63ca166450922a373c7409c5d26b00b, with only standard logical axioms. The companion is not counted as an additional main-module result.

These two local corrections do not imply the entire article is invalid; we have not audited every subsequent specialized inequality or claim. Neither authors nor publisher have been contacted.

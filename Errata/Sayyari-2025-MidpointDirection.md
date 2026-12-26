# Sayyari–Furuichi–Barsam (2025): reversed sign in a proof line

**Source:** Yamin Sayyari, Shigeru Furuichi and Hasan Barsam, *Some inequalities related to harmonically convexity with applications in Tsallis entropy and means*, Journal of Mathematical Inequalities 19(3), 793–810 (2025), DOI [10.7153/jmi-2025-19-51](https://doi.org/10.7153/jmi-2025-19-51). Theorem 2.5(1), printed [p.797](https://files.ele-math.com/articles/jmi-19-51.pdf#page=5), and its proof's first displayed inequality on [p.798](https://files.ele-math.com/articles/jmi-19-51.pdf#page=6) were both visually inspected.

The theorem correctly states that the mean of the paired harmonic-midpoint values of f is at most F(t). The preceding individual inequalities on p.797 have the correct direction. In the final summed display on p.798, the comparison is reversed. This is a local proof sign typo, **not a counterexample to the theorem**.

Exact counterexample to the reversed comparison: choose n=2, x₁=1, x₂=2, t=0 and f(z)=1/z² on [1,2]. In reciprocal coordinates g(v)=f(1/v)=v² is convex on [1/2,1], so the function satisfies harmonic convexity. Both harmonic midpoints are 4/3; the midpoint mean is 9/16, but F(0)=(1+1/4)/2=5/8. The reversed line would assert 9/16≥5/8, which is false.

Correct local comparison: let yᵢ=1/xᵢ and use a pairing involution σ (the original reversal is one). Put qᵢ=t yᵢ+(1−t)y_{σ(i)}. The average of qᵢ and q_{σ(i)} equals (yᵢ+y_{σ(i)})/2. Convexity of g bounds its value at that average by (g(qᵢ)+g(q_{σ(i)}))/2. Sum over all finite nonempty indices; reindex the second sum by σ and divide by the positive cardinality. This proves exactly the original theorem's stated pointwise direction, more generally for any pairing involution. No claim about independently reproving the integral clause is made here.

**Lean evidence:** [SayyariMidpointDirection.lean](SayyariMidpointDirection.lean) proves corrected, reciprocal_convex and printed_counterexample; all three declarations pass strict compilation. The companion is outside the main-module count. The previous checked [Batch09 proposition](../LeanMathProofs/Batch09/SayyariHarmonicPairedMeans.lean) is unaffected. No matching official corrigendum surfaced in focused public searches for the title, DOI and erratum/correction terms.

中文：原刊定理2.5(1)本身方向正确，证明末尾第798页的汇总不等式误写成反方向。取 f(z)=1/z²，x₁=1、x₂=2、t=0，可直接验证 9/16<5/8。修正后的正确不等式已在任意非空有限索引与配对对合下经 Lean 验证。此为局部笔误，未宣称作者或期刊正式确认。

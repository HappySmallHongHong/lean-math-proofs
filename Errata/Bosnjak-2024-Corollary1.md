# Bošnjak et al. (2024): derivative interval in Corollary 1

**Source:** Bošnjak, Krnić, Moradi and Sababheh, *Jensen-type inequalities in terms of Lipschitzianity*, Mathematical Inequalities & Applications 27 (2024), DOI [10.7153/mia-2024-27-32](https://doi.org/10.7153/mia-2024-27-32), [printed p.475, Corollary 1, equations (11)–(12)](https://files.ele-math.com/articles/mia-27-32.pdf#page=5). The printed derivative-supremum interval [a,b] was visually checked independently.

For positive a,b and convex differentiable f with f(0)=0, the two claimed estimates use a constant L defined by the supremum of |f'| on [a,b]. This interval does not contain all arguments used in the inequalities. Set f(t)=t⁶ on the nonnegative reals, a=1 and b=2. The function is convex and differentiable, with f(0)=0; the derivative supremum on [1,2] is 192. The additive gap is 3⁶−1⁶−2⁶=664, whereas 4Lab/(a+b)=512. Thus (11) fails. In (12), the upper budget after subtracting the gap is −152, while the absolute difference of the weighted deviations is 180, so (12) fails as well.

**Corrected sufficient hypothesis:** bound the absolute derivative by L throughout [0,a+b], rather than [a,b]. Assume positive a,b, L≥0, convexity on [0,a+b], f(0)=0, and a derivative within the interval whose absolute value is bounded there. The mean value inequality gives an L-Lipschitz bound on the whole interval. Extend f to the nonnegative reals by clipping the argument at a+b; the extension preserves the Lipschitz bound. Then the independently formalized valid Theorem 3 supplies the sum of absolute deviations estimate. Convexity and f(0)=0 imply the additive gap is nonnegative; consequently both corrected (11) and (12) follow.

**Lean verification:** [BosnjakCorollaryInterval.lean](BosnjakCorollaryInterval.lean) verifies the hypotheses of the exact counterexample, both failed inequalities and the corrected general estimates. It imports [the independently checked Theorem 3](../LeanMathProofs/Batch09/BosnjakLipschitzAdditiveGap.lean). The standalone companion is not counted as another main module; no conclusion about the validity of unrelated results in the source is implied.

中文：原文使用 [a,b] 上的导数绝对值上确界，无法控制 0 与 a+b 处的函数值。反例 f(t)=t⁶、a=1、b=2 使两条估计均失败；改为在 [0,a+b] 上控制导数，并利用中值定理与凸性后，两条修正估计均得到 Lean 验证。本条是独立局部勘误，不代表作者或期刊确认。

No matching official correction surfaced in focused public searches using the title, DOI and erratum/correction terms.

# Corollary 2.4: the positivity of the logarithm is missing

**Source:** Yonghui Ren, *Some generalized refinements and reverses of convex functions and applications*, Journal of Mathematical Inequalities 20(3) (2026), 1147–1160, [DOI 10.7153/jmi-2026-20-69](https://doi.org/10.7153/jmi-2026-20-69), [publisher PDF p.1151](https://files.ele-math.com/articles/jmi-20-69.pdf#page=5). Corollary 2.4 follows Theorem 2.3. The printed page was visually checked. A bounded DOI/title/erratum search on 2026-12-26 did not locate a formal correction. This independent note does not imply the author or journal agrees.

The corollary asserts the two exponential-gap comparisons for every positive log-convex function on [0,1]. Its proof substitutes log f into Theorem 2.3, whose convex input is required to be nonnegative. Positive f alone does not guarantee log f≥0.

Let f(x)=2^(8|x−1/2|−8). This function is strictly positive and its logarithm is convex because the absolute value is convex and log 2>0. Its exact values at 0,1,1/2,1/4 are 1/16,1/16,1/256,1/64. At ν=1/4, r=min(ν,1−ν)=1/4, the left-hand difference is 1/4−1/16=3/16, whereas the middle difference is 1/16−1/64=3/64. The claimed lower inequality is strictly reversed.

**Corrected sufficient hypothesis:** require f≥1 throughout [0,1], and retain log-convexity. Write g=log f, r=min(ν,1−ν), R=max(ν,1−ν), x=(1−ν)g(0)+νg(1), y=g(ν), m=g(1/2). Ordinary convexity on the left half and on the right half (by reflection) gives
2r((g(0)+g(1))/2−m) ≤ x−y ≤ 2R((g(0)+g(1))/2−m).
Since g(0),g(1)≥0, the corresponding right endpoints r(g(0)+g(1)), x, R(g(0)+g(1)) are ordered. For w≤z≤x and z−w≤x−y, the exponential increment satisfies exp z−exp w≤exp x−exp y: factor each increment as exp(z)(1−exp(w−z)) or exp(x)(1−exp(y−x)) and use monotonicity and nonnegativity of both factors. Applying this comparison twice proves the two desired bounds. Real-power/log identities recover the original expressions exactly. We assert sufficiency, not necessity of f≥1 for an individual f.

The [Lean companion](RenLogConvexRange.lean) proves the positive log-convex counterexample, both rational witness gaps, general midpoint gap inequalities and the full corrected corollary in its original power expressions.

中文：正的对数凸函数并不保证对数非负。原推导缺少 f≥1 的充分条件；精确反例使下界不成立，补足该条件后双边不等式严格形式化验证。

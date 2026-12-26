# Stević (2026), Lemma 3: sign of the logarithmic ratio / 对数比值正性勘误

**Type:** false positivity assertion on the printed parameter range; sharp corrected parameter condition for the positivity clause only. Independent mathematical observation, not a publisher or author correction.

**Source:** Stevo Stević, *Some analytic inequalities and their applications to a class of real sequences*, Journal of Mathematical Inequalities 20(2), 613–627 (2026), [DOI 10.7153/jmi-2026-20-37](https://doi.org/10.7153/jmi-2026-20-37). See [p.614, parameter β>−1](https://files.ele-math.com/articles/jmi-20-37.pdf#page=2), [p.616, definition (10)](https://files.ele-math.com/articles/jmi-20-37.pdf#page=4), and [p.617, Lemma 3, Eqs. (18), (22)](https://files.ele-math.com/articles/jmi-20-37.pdf#page=5). The typeset publisher pages were visually checked, not merely OCR. A bounded title/DOI search for erratum/correction/corrigendum on 26 December 2026 located no separately published correction.

## Counterexample / 反例

For β>−1, k≥2 and t>0 write

    N(β,k,t) = k log(1+t/(k+β)) − (k−1) log(1+t/(k−1+β)),
    D(β,k,t) = log(1+t/(k−1+β)) − log(1+t/(k+β)),
    F(β,k,t) = N(β,k,t)/D(β,k,t).

The printed Eq. (18) asserts positivity of F(β,k−1,t) and its strict comparison to F(β,k,t). Choose β=−1/2, t=1/4 and k=3 in (18), so the required positive term is F(−1/2,2,1/4), with valid index 2. The numerator is log(49/54)<0 and the denominator is log(3/2)−log(7/6)>0. Therefore F(−1/2,2,1/4)<0. The paper's proof step (22) concludes that a factor proportional to β is strictly positive, which is not justified for the admitted negative β. The counterexample does not rely on the possible undefined index k−1=1 when k=2.

## Corrected uniform positivity condition / 修正后的统一正性条件

Fix β>−1 and any real k≥2 (hence in particular any integer index k≥2). Then

    F(β,k,t)>0 for every t>0  if and only if  β≥0.

Proof: D>0 follows directly from strict monotonicity of log because 0<k−1+β<k+β. The numerator vanishes at zero, and its exact derivative in t is

    ∂N/∂t = (β+t) / ((k+β+t)(k−1+β+t)).

The denominator is positive for t≥0. For β≥0 this derivative is strictly positive on t>0, so N>0 there. For −1<β<0 and 0<t≤−β, the derivative is negative inside (0,t); hence N<0 and F<0. In particular choosing t=−β/2 disproves uniform positivity for every negative admitted β. The condition β≥0 is thus sharp for the uniform positivity clause. It also ensures positivity of F(β,k−1,t) when k≥3, but no assertion is made here about the strict comparison across k or the limit in the other clauses.

中文：原来允许 β>−1，却把负 β 也当成保证正性的条件。取 β=−1/2、t=1/4，原式 k=3 要求的 f₂ 实际为负。修正后的精确结论是：对任意固定 k≥2，所有 t>0 时比值均严格为正，当且仅当 β≥0。负 β 时在 0<t≤−β 范围严格为负。本记录只修订这项统一正性，不宣称整条引理的其他比较、极限或后续定理均已修正。

## Lean evidence

[StevicLogRatioPositivity.lean](StevicLogRatioPositivity.lean) verifies the denominator sign, positive/negative cases, exact necessary and sufficient condition, and the explicit counterexample. Its five public declarations strictly compile in Lean 4.19.0 with Mathlib c44e0c8ee63ca166450922a373c7409c5d26b00b and only standard logical axiom dependencies; the companion is not counted in the main 60. Neither the author nor publisher has been contacted.

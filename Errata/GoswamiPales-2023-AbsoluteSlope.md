# Proposition 3.4: absolute slope is required

**Source:** A. R. Goswami and Z. Páles, *On approximately convex and affine functions*, Journal of Mathematical Inequalities 17(2) (2023), 459–480, [DOI 10.7153/jmi-2023-17-31](https://doi.org/10.7153/jmi-2023-17-31), [publisher's PDF, p.468](https://files.ele-math.com/articles/jmi-17-31.pdf#page=10). Proposition 3.4, with Eqs. (5), (10), (14), (21). The published proposition requires the ordinary one-sided error-slope condition, while its own proof assumes the absolute version. We checked the printed page and the definitions in context. Searches for a formal erratum using the title, DOI and proposition number on 2026-12-26 did not locate one; this note is independent and not author-confirmed.

## Exact counterexample to the printed hypothesis

Take the nonempty open interval I=(0,1), error function Φ(t)=1+t for 0≤t<1, f(u)=0 and φ(u)=1/(1−u). The error is increasing and nonnegative, and f is Φ-affine since its weighted affine residual vanishes and the nonnegative weighted errors bound it. The ordinary slope condition holds for every x,u∈I: (x−u)φ(u)=(x−u)/(1−u)<1≤Φ(|x−u|). For x=1/2 and y=9/10, however, the slope difference in absolute value is 8, whereas 2Φ(|y−x|)/|y−x|=7. Thus the printed conclusion is false. This is a counterexample on the stated open interval, not an endpoint issue.

## Corrected proposition

Assume the absolute slope hypothesis from Eq. (14) instead: |f(u)−f(x)−(u−x)φ(u)|≤Φ(|u−x|) for each x,u in the domain. For x≠y, add the two signed residuals with arguments interchanged. Their sum is (y−x)(φ(x)−φ(y)); the triangle inequality bounds its absolute value by 2Φ(|y−x|). Divide by the strictly positive distance. For x=y both sides of the desired inequality are zero by the definition of the transformed error. This directly proves the claimed transformed Hölder property and does not separately require Φ-affinity or monotonicity once the absolute slope bound is given.

The [Lean companion](GoswamiPalesAbsoluteSlope.lean) verifies strict increase, error nonnegativity, the zero function's affine inequality, the full one-sided slope condition, the exact rational witness, and the corrected general theorem (including equal points). This is a local statement correction, consistent with the absolute-slope wording of the source proof; no conclusion about the rest of the article follows.

中文：原命题3.4的单侧斜率条件不足，改为式(14)绝对斜率条件。严格反例在开区间内，修正证明只用三角不等式，原文证明已采用更强条件。

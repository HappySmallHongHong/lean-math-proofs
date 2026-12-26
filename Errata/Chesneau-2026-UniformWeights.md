# Equality clause correction in Chesneau (2026) / 等号成立条件更正

Source: Christophe Chesneau, *Extending the Scope of the Nesbitt Inequality: A Parametric and Functional Approach*, IJOPCM 19(4), Dec. 2026, [DOI 10.15849/ijopcm.v19i4.99](https://doi.org/10.15849/ijopcm.v19i4.99), [official PDF](https://ijopcm.zuj.edu.jo/index.php/IJOPCM/article/download/99/60/351#page=12). Theorem 4.1 and Corollary 4.2 state sufficient equality in the functional/power inequality when p=0 and all weights equal (Cor. 4.2 already fixes p=0). This clause is false for strictly convex increasing f, including f(t)=t² (q=2 in Cor. 4.2).

Choose n=3, all weights 1, x=(1,1,2), p=0, q=2. Denominators all equal 4; LHS=3/8, RHS=1/3, so inequality is strict, not equality. The main inequality is not refuted.

Correct statement for the precisely checked scope n=3, p=0, q=2, and all weights w>0: equality holds **iff a=b=c**, as witnessed by the exact gap
((a-b)²+(b-c)²+(c-a)²)/(3w²(a+b+c)²).
More generally for uniform positive weights and p=0, a strictly convex f gives equality only when all x equal (strict Jensen); affine f instead does give equality automatically. The formal companion is intentionally scoped to the quadratic three-variable case rather than claiming to verify every functional equality case.

原文定理4.1和推论4.2在 p=0 且权重相等时宣称必有等号；取三个正数1、1、2，权重均1，f(t)=t²，即得左边3/8>右边1/3。原不等式本身并未被否定。上述精确差值恒等式证明了三变量、同一正权重、q=2时的修正等号条件为 a=b=c。对严格凸函数一般情形，Jensen严格性也要求所有 x 相等；此处形式化仅覆盖已明确验证的三变量平方情形。

Formal companion: [ChesneauUniformWeightsEquality.lean](ChesneauUniformWeightsEquality.lean); declarations `counterexample`, `gap`, and `corrected` passed the independent strict Lean check. This is separate errata evidence, not counted among the main proof modules. See [VERIFICATION](VERIFICATION.txt).

This is an independent correction note, not an author-approved or publisher-issued erratum. Scope is restricted to the formal result stated above.

As of 26 December 2026, bounded searches for the DOI and paper title with correction/erratum terms did not locate a separately published correction. This is not exhaustive.

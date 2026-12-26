# Independent correction / 独立勘误: para-hyperbolic Corollary 3

**Source:** Jan Jekl and Josef Rebenda, *Hyperbolic Extension of Parabolic Trigonometry: Wilker, Lazarević, Wu-Debnah, Cusa-Huygens and Shafer Type Inequalities*, Axioms 15(6), 389 (2026), [DOI 10.3390/axioms15060389](https://doi.org/10.3390/axioms15060389), [§5 Corollary 3; definition Eq.(10)](https://www.mdpi.com/2075-1680/15/6/389). Publisher full text checked. This note is independent, not an author-issued corrigendum.

**Printed claim / 原刊陈述:** With 0<x<2/3, α,β>0, r≥2sβ/α and s≥max(α/β,1), Corollary 3 claims
$$
\frac{\alpha}{\alpha+\beta}(x/{}_{p}sh(x))^r + \frac{\beta}{\alpha+\beta}(x/{}_{p}th(x))^s < 1.
$$
The source defines the unique y={}_p sh(x)∈(0,1) via x=y−y³/3, and {}_p th(x)=y/(1+y²).

**Counterexample / 反例:** Take y=3/4, x=39/64 (the unique algebraic root gives {}_p sh(x)=3/4), and {}_p th(x)=12/25. Set α=β=1, s=4, r=8. All printed assumptions hold. Then x/sh(x)=13/16 and x/th(x)=325/256. In particular (325/256)^4>2, hence
$$
\tfrac12(13/16)^8+\tfrac12(325/256)^4>1,
$$
the reverse of the claimed inequality. All calculations are exact rational inequalities, not floating-point tests.

**Corrected sufficient range / 修正后充分条件:** Require 0<s≤min(α/β,1), retaining r≥2sβ/α and all other hypotheses. Put A=x/sh(x), B=x/th(x), p=sβ/α; then 0<A<1, 1<B<2, and A²+B<2 by the algebraic identities in the paper's valid Thm5. Therefore A^r ≤ (A²)^p < (2−B)^p. Since 0<p≤1 and 0<s≤1, concavity of positive powers (Bernoulli's inequality at 1) gives
$$
(2-B)^p \le 1+p(1-B),\qquad B^s\le 1+s(B-1).
$$
Multiplying by α/(α+β) and β/(α+β), the linear correction terms cancel exactly. This gives strict inequality <1 under the repaired range. This is a rigorously verified sufficient range, not a full characterization of valid (r,s).

**Formal evidence:** Companion [ParaHyperbolicCorollary3.lean](ParaHyperbolicCorollary3.lean), namespace declarations `counterexample` and `corrected`. The main Batch10 `ParaHyperbolicWilker.root_exists` separately proves existence and uniqueness of the source root; the companion uses that exact parametrization. Strict Lean4.19.0, mathlib pinned c44e0c8ee63ca166450922a373c7409c5d26b00b. No sorry, custom axioms or native computation. Main Thm 5 remains valid, excluded neither it nor its proof from the main corpus. The source proof also prints the derivative of its auxiliary function with the opposite overall sign: the derivative is sβ/(α+β) times [B^(s−1) − (2−B)^(sβ/α−1)]. The repair above uses concavity rather than that derivative. No matching official correction surfaced in focused title/DOI searches.

中文：原刊将指数 s 的范围写成下界，实际在该范围内不等式并不总成立。取上述完全有理数反例即可否定原命题；把指数限制改为 0<s≤min(α/β,1)，可利用凹函数的幂切线不等式严格证明修正版本。并未断言新范围是所有可行参数的充要条件。

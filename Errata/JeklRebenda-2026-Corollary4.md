# Jekl–Rebenda (2026): Corollary 4 exponent range

**Source:** Jan Jekl and Josef Rebenda, *Hyperbolic Extension of Parabolic Trigonometry: Wilker, Lazarević, Wu-Debnah, Cusa-Huygens and Shafer Type Inequalities*, Axioms 15(6), 389 (2026), DOI [10.3390/axioms15060389](https://doi.org/10.3390/axioms15060389), [publisher HTML, §5 Corollary 4](https://www.mdpi.com/2075-1680/15/6/389). The original source formula and its stated s≥1 assumption were checked, not inferred solely from the preceding defective Corollary 3.

Let x=y−y³/3 with 0<y<1, A=x/y, C=1+y². The source upper bound on A^s is 8/[2(√(C^(2s)+8)+C^s)], with s≥1. For nonnegative c define b=4/(√(c²+8)+c). It is the positive root of b²+c b=2; for nonnegative a, a<b is equivalent to a²+c a<2. Thus the source assertion is exactly equivalent to (A^s)²+C^s A^s<2 (with c=C^s).

**Exact counterexample:** y=3/4, x=39/64, s=4, so A=13/16, C=25/16, and AC=325/256. Already (AC)^4>2, hence the required quadratic inequality is false; the displayed radical bound is false as a consequence. These are exact inequalities rather than rounded evaluations.

**Corrected sufficient condition:** use 0<s≤1. The source's valid Theorem 5 gives A²+AC<2. Put B=AC>1, so 0<2−B<1. Then (A²)^s<(2−B)^s. By concavity of z↦z^s in this exponent range, (2−B)^s≤1+s(1−B) and B^s≤1+s(B−1). Summation yields (A^s)²+C^s A^s<2, and the root equivalence proves the full radical inequality in the corrected range. This is a sufficient condition, not necessarily a complete characterization of all valid exponents.

**Lean evidence:** [ParaHyperbolicCorollary4.lean](ParaHyperbolicCorollary4.lean) checks the root identity/equivalence, exact numeric counterexample and general corrected source inequality. It is a separate non-counted companion, distinct from the [earlier Corollary 3 erratum](JeklRebenda-2026-Corollary3.md). No matching official correction surfaced in focused title/DOI searches; not an author-endorsed corrigendum.

中文：原刊推论4的指数 s≥1 不足以保证根式上界成立；这里严格把原不等式等价为一元二次不等式，并以 y=3/4、s=4 给出精确反例。将指数条件换成 0<s≤1 后，经 Lean 核验整个修正不等式成立，不宣称该范围是全部有效指数的充要条件。

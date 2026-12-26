# Zuo–Ren (2026): signed values and undefined gap ratios / 有符号取值与分母问题

**Type:** mathematical counterexamples to two increasing-function clauses, plus a necessary ratio-domain qualification. Independent observations; not official author-issued corrections.

**Source:** Junmei Zuo and Yonghui Ren, *Power-type inequalities in the framework of p-convexity with applications to matrix inequalities*, Journal of Mathematical Inequalities 20(1), 247 ff. (2026), [DOI 10.7153/jmi-2026-20-16](https://doi.org/10.7153/jmi-2026-20-16), [Theorem 2.1, p.250](https://files.ele-math.com/articles/jmi-20-16.pdf#page=4), [Theorem 2.2, p.252](https://files.ele-math.com/articles/jmi-20-16.pdf#page=6), [Theorem 2.3, p.253](https://files.ele-math.com/articles/jmi-20-16.pdf#page=7). A bounded search using title/DOI and erratum/correction/corrigendum terms on 26 December 2026 did not identify a separate published correction.

## Theorem 2.1, p=1, increasing case

For an ordinary convex g on [0,1], define A(t)=(1−t)g(0)+tg(1), Dₘ(t)=A(t)ᵐ−g(t)ᵐ. The claimed increasing-function ratio Dₘ(α)/Dₘ(β)≤(1−α)/(1−β) is not valid for arbitrary real-valued g.

Set g(t)=t²−2/5, α=1/4, β=1/2, m=2. The function is strictly increasing and convex on [0,1]. Exact values are

- D₂(1/4)=−117/1280;
- D₂(1/2)=−1/80, nonzero;
- their ratio is 117/16, strictly larger than 3/2.

These are rational equalities, not numerical evidence.

## Theorem 2.3, increasing log-convex case

Take f(t)=exp(g(t)) with the same g. Then f is positive, strictly increasing, and log-convex, since log f=g. Moreover log(f(0)^(1−t) f(1)^t)=A(t). Thus the printed power-log gap ratio is exactly the preceding false inequality; positivity of f does not ensure that log f is nonnegative. The Lean companion proves the log identity and verifies the hypotheses and counterexample.

中文：定理2.1的实值凸函数允许负数，在p=1、m=2时反例比值为117/16>3/2；定理2.3把 f 换成 exp(g)，仍满足正值、严格单调和对数凸，但 log f 有负值，故同一反例仍然有效。

## Corrected scope, including Theorem 2.2 denominator / 修正范围

Require g≥0 across the interval (equivalently f≥1 in the log-convex application) in addition to the respective monotonicity and convexity. For α≤β in (0,1), the following universally well-defined inequalities hold:
- increasing g: (1−β)Dₘ(α)≤(1−α)Dₘ(β);
- decreasing g: αDₘ(β)≤βDₘ(α).

To justify the increasing case, convexity gives (1−β)(A(α)−g(α))≤(1−α)(A(β)−g(β)) by evaluating the chord through α and 1. Since all g(t) and A(t) are nonnegative and nondecreasing, the factors Σ from k=0 to m−1 of A(t)^(m−1−k)g(t)^k in the power difference are nonnegative and nondecreasing. Multiplying the inequalities proves the claimed cross-multiplied form. The decreasing case follows using the chord through 0 and β and the corresponding reverse monotonicity of the factors. This argument holds in ordinary coordinates and applies to any valid transformed convex coordinate where the stated nonnegativity and monotonicity assumptions hold. We only assert the repaired p=1 and log-convex clauses here, not every p-generalization in the article.

If Dₘ(β)>0 the ratio forms follow by division. Without it, even the source's nonnegative convex Theorem 2.2 has a zero-denominator problem: g(t)=1+t is positive, strictly increasing and affine, and Dₘ(t)=0 for every natural m and every t. Use the cross-multiplied statement generally, and only divide with a positive gap.

中文：修正是在相应凸函数的值域上补充非负条件（对数凸情形要求 f≥1），并明确分母严格为正时才能写作比值；否则保留交叉相乘形式。原文定理2.2虽然已有非负条件，但没有排除仿射函数导致的0/0。

## Lean evidence

[ZuoRenSignedPowerGap.lean](ZuoRenSignedPowerGap.lean) checks the strict increasing convex signed counterexample, its log counterpart, and exact zero affine gap. The separate main module [ZuoRenPowerConvexGap.lean](../LeanMathProofs/Batch08/ZuoRenPowerConvexGap.lean) proves both corrected increasing/decreasing general finite-power cross-multiplied statements and their ratio forms under a positive denominator for nonnegative convex functions. Both files were strictly compiled with standard logical axiom dependencies only. The errata companion is not counted as an additional main theorem.

The observations are scoped to the explicit clauses above; the entire article has not been audited and no author or publisher endorsement is claimed.

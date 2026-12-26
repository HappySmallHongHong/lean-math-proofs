# Zuo–Ren (2026), Theorem 2.5(i): incorrect coefficient / 递减情形系数错误

**Primary source / 原出处:** Junmei Zuo, Yonghui Ren, *Power-type inequalities in the framework of p-convexity with applications to matrix inequalities*, Journal of Mathematical Inequalities 20(1) (2026), 247–265, [DOI 10.7153/jmi-2026-20-16](https://doi.org/10.7153/jmi-2026-20-16), [p.253, Theorem 2.5(i)](https://files.ele-math.com/articles/jmi-20-16.pdf#page=7). The theorem states for a nonnegative convex decreasing function f on [0,1], positive integer m, 0<α<β≤1/2, the lower bound
```
(f(0)^m-f(α)^m)/(f(0)^m-f(β)^m) ≥ α(1−α)/(β(1−β)).
```
This claimed bound fails even with a strictly decreasing affine function and strictly positive denominator.

**Exact counterexample / 精确反例:** f(t)=1−t, m=1, α=1/4, β=1/2. The left-hand ratio is (1/4)/(1/2)=1/2, but the printed right-hand side is (3/16)/(1/4)=3/4. All hypotheses are satisfied, and 1/2<3/4. This counterexample is independently encoded in `ZuoRenDecreasingPowerRatio.counterexample`.

**Corrected bound / 修正结果:** for nonnegative convex f, positive integer m, 0<α≤β≤1, and f(0)^m−f(β)^m>0,
```
(f(0)^m-f(α)^m)/(f(0)^m-f(β)^m) ≥ α/β.
```
Indeed g=f^m is convex since t↦t^m is nondecreasing convex on the nonnegative line, so f(α)^m ≤ (1−α/β)f(0)^m+(α/β)f(β)^m. Rearranging and dividing by the positive denominator gives the corrected bound. Affine f(t)=1−t and m=1 attain equality for every 0<α≤β≤1. Hence no larger universal coefficient is possible under the printed conditions. Monotonicity of f is not needed once the positive-denominator hypothesis is supplied.

**说明:** 原文声称更强的系数 α(1−α)/(β(1−β))，反例给出 1/2<3/4；这不是除零问题。正确的普遍下界是 α/β，且仿射函数在 m=1 时达到等号。证明依赖非负整数幂保持凸性以及割线不等式。只修正第 2.5(i) 项，不对该篇其他未验证结论作出否定判断。

**Verification:** [ZuoRenDecreasingPowerRatio.lean](ZuoRenDecreasingPowerRatio.lean) was strictly checked on Lean 4.19.0, mathlib c44e0c8ee63ca166450922a373c7409c5d26b00b with warningAsError; all three public declarations depend on only propext, Classical.choice, Quot.sound. This is an independent mathematical check, not an author-approved erratum. A bounded title/DOI search on 26 December 2026 did not identify a separate correction. Neither authors nor publisher were contacted. No global priority claim is made.

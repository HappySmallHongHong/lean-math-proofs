# Chesneau (2025), Theorem 3.1: domain of subadditivity / 次可加性定义域勘误

**Type:** mathematical counterexample to the global conclusion; independent observation, not an official author-issued revision.

**Source:** Christophe Chesneau, *On inequalities related to generalized sigmoid functions*, Advances in Mathematics: Scientific Journal 14(4), 405–415 (2025), [DOI 10.37418/amsj.14.4.5](https://doi.org/10.37418/amsj.14.4.5), [publisher PDF, p.410, Theorem 3.1](https://www.research-publication.com/amsj/uploads/papers/vol-14/iss-04/AMSJ-2025-N04-05.pdf#page=6). The paper's Definition 2.1 on p.407 uses strict subadditivity. A bounded title/DOI search for corrigendum, erratum and correction on 26 December 2026 found no separate published revision.

## Counterexample / 反例

Write σ(t)=exp(g(t))/(1+exp(g(t))). The source asserts subadditivity throughout ℝ given exp(g(t))+1−t g′(t)≥0. Let g(t)=−t². It is differentiable and the hypothesized expression is exp(−t²)+1+2t²>0 at every t. Yet

- σ(2)+σ(−2)=2/(1+exp(4)) < 1/2 = σ(0)=σ(2−2).

The strict comparison uses exp(4)≥1+4>3, not approximation. Thus the global conclusion fails even in its non-strict interpretation.

## Corrected statements / 修正命题

For a differentiable real function g, assume exp(g(t))+1−t g′(t)≥0 for every t>0. Then σ(x+y)≤σ(x)+σ(y) for all x,y≥0. Separately, if the assumption holds for every t<0, then the same non-strict inequality holds for all x,y≤0.

For nonzero t the exact derivative of σ(t)/t is

    −exp(g(t))·(exp(g(t))+1−t g′(t)) / (t²·(1+exp(g(t)))²).

It is nonpositive on each respective open half-line. Hence the ratio is decreasing in the non-strict sense there. For positive x,y, the ratio at x+y is at most each ratio at x,y; multiply by x,y and add. For negative x,y the ratio at x+y is at least each ratio at x,y, and multiplication by negative numbers reverses the comparisons. If a variable is zero, σ(0)>0 settles the inequality.

These are expressly **non-strict** conclusions under the original non-strict derivative hypothesis; the paper's strict definition is not being asserted under that hypothesis. No inequality is asserted for opposite-sign pairs. This note does not claim that the paper's other results are invalid.

中文：取 g(t)=−t²，原先的导数条件在所有实数上严格满足，但 x=2、y=−2 时次可加性反向。正确的修正是分别限制在非负或非正同号输入，并采用非严格不等式；比值 σ(t)/t 的导数非正只保证相应半轴上的单调性，不能跨越 t=0 或据此自动推出严格次可加性。

## Lean evidence

[ChesneauSigmoidSubadditivity.lean](ChesneauSigmoidSubadditivity.lean) verifies `counterexample_condition`, `counterexample`, `corrected_nonnegative`, and `corrected_nonpositive`. All four have been strictly compiled in Lean 4.19 with Mathlib c44e0c8ee63ca166450922a373c7409c5d26b00b and depend only on standard logical axioms. This standalone companion is not counted in the main-module totals.

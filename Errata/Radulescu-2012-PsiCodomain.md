# Rădulescu et al. (2012), Theorem 3.5 codomain correction / 定理 3.5 的陪域笔误

**Type:** minor mathematical notation/codomain error. Independent observation; not represented as an author- or publisher-issued correction.

**Source:** Sorin Radulescu, Marius Radulescu, José Luis Díaz-Barrero, Petrus Alexandrescu, *Two families of cyclic inequalities*, Mathematical Inequalities & Applications 15(1), 199–209 (2012), [DOI 10.7153/MIA-15-16](https://doi.org/10.7153/MIA-15-16), [publisher PDF, p.207, Theorem 3.5 and Table 2](https://files.ele-math.com/articles/mia-15-16.pdf#page=9). A bounded search of title/DOI with erratum, corrigendum, and correction terms on 26 December 2026 did not locate a separately published correction.

## Printed notation and exact counterexample / 反例

The displayed definition declares `ψ : ℕ → ℕ` with ψ(r) = ln(4ʳ+9ʳ)/ln(8/5). However, 5 < ψ(1) < 6, so ψ(1) is not a natural number. This is also consistent with the decimal-valued table in the paper.

The exact rational comparisons (8/5)⁵ < 13 < (8/5)⁶ hold by integer arithmetic. Strict monotonicity of log and ln(8/5)>0 turn them into 5 ln(8/5) < ln 13 < 6 ln(8/5), hence the strict bracket. This is an exact argument, not numerical approximate evaluation.

## Corrected scope / 修正范围

The formula defines a positive real-valued function, ψ:ℕ→ℝ, since 4ʳ+9ʳ>1 and ln(8/5)>0. The necessary bound n≤ψ(m) and its linear estimate are meaningful with this real codomain; those statements were already formalized in [Batch06/RadulescuUpperExponentBound.lean](../LeanMathProofs/Batch06/RadulescuUpperExponentBound.lean). The notation correction does not refute those inequalities or claim the paper's main results are false.

中文：原文第207页定理3.5把 ψ 的值域写成自然数，但实际对数比 ψ(1)=ln(13)/ln(8/5) 严格处于5与6之间。由上面的整数幂精确比较可得结论，非小数近似。把陪域改为实数即可，且该函数为正；原文的上界不等式仍可成立，早已在第六批中按实数形式严格验证。

## Lean evidence / 证据

[RadulescuPsiCodomain.lean](RadulescuPsiCodomain.lean): `bracket`, `not_nat`, `real_defined`. Independently compiled with Lean 4.19, Mathlib c44e0c8ee63ca166450922a373c7409c5d26b00b, strict warning-as-error and standard logical axioms only. Standalone errata companion, not counted toward new main modules.

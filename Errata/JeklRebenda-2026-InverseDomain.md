# Jekl–Rebenda (2026): inverse para-hyperbolic tangent domain

**Source:** Jan Jekl and Josef Rebenda, *Hyperbolic Extension of Parabolic Trigonometry: Wilker, Lazarević, Wu-Debnah, Cusa-Huygens and Shafer Type Inequalities*, Axioms 15(6), 389 (2026), DOI [10.3390/axioms15060389](https://doi.org/10.3390/axioms15060389), [publisher's article](https://www.mdpi.com/2075-1680/15/6/389). Section 2 explicitly specifies the range of para-hyperbolic tangent; Eq. (8) and (10) give its polynomial parametrization, Section 6 Theorems 6 and 7 quantify over 0<x<2/3. The publisher's original HTML math and theorem statements were checked independently.

For a nonnegative parameter y∈[0,1], set p(y)=y−y³/3 and q(y)=y/(1+y²). The source para-hyperbolic angle is x=p(y), and its tangent value is q(y). In particular, q(y)≤1/2 follows from (y−1)²≥0; equality holds at 1. Strict monotonicity and continuity give the exact range [0,1/2] and uniqueness of the inverse parameter. The source itself states the full odd-extension range [−1/2,1/2].

Theorems 6 and 7 nevertheless claim inequalities involving the inverse para-hyperbolic tangent for every x∈(0,2/3). For example x=3/5 belongs to the printed interval but exceeds 1/2; there is no real angle in the defined domain with tangent 3/5. Thus the inverse expression is not defined at this input. This is a domain defect, not a numerical strict reversal of a defined expression.

**Correction:** inverse-tangent comparisons are valid on 0<x≤1/2 (the endpoint has inverse angle 2/3). Both right-hand forward-function bounds from Theorems 6 and 7 are valid on their original 0<x<2/3. If y represents x with p(y)=x, and z represents the inverse with q(z)=x, the corrected chains are

- x/(1+x²) < q(y) < p(z);
- q(y) < 3x/(1+2√(1+x²)) < p(z).

The formal proof uses strict monotonicity of p and q on [0,1], the intermediate value theorem for their ranges, and direct algebraic estimates for 0<y<1. In particular, q(y)<p(y)<y, hence q(p(y))<q(y). The Shafer bound follows from √(1+p(y)²)≤1+p(y)²/2 and p(y)²<y², not from the invalid change of inequality direction in the source proof of Theorem 7: its negative square-root term is bounded **above**, but the next line uses it as a lower bound. The theorem's forward inequality is nevertheless correct. Since q(z)=x, p(z)>x also holds at the endpoint z=1.

**Lean evidence:** [ParaHyperbolicInverseDomain.lean](ParaHyperbolicInverseDomain.lean) verifies exact range, monotonicity, the nonexistence counterexample, forward bounds, and the complete corrected inverse-domain chains in the equivalent source parametrization. Independent local correction, not author- or publisher-issued corrigendum. Focused title, DOI and erratum/corrigendum searches on 2026-12-26 found no matching formal correction.

中文：原文自己给出了函数值域 [−1/2,1/2]，但定理6、7将其反函数用于 (0,2/3)，其中 x=3/5 无定义。正确的正半轴反函数比较范围为 (0,1/2]；原先不含反函数的两项下界仍在 (0,2/3) 成立。另指出定理7证明中的不等式方向推理错误，并给出经 Lean 核验的独立正确证明。

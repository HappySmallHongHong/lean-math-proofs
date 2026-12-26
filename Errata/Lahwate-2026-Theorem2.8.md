# Lahwate et al. Theorem 2.8: geometric h-convex ratio inequalities

**Source:** M.R. Lahwate, M.A. Ighachane, D. El Moutawakil, *Further inequalities for (Mφ,G) h-convex functions with applications*, JMI 20 (2026), Theorem 2.8, printed p.935, DOI [10.7153/jmi-2026-20-55](https://doi.org/10.7153/jmi-2026-20-55), [primary PDF](https://files.ele-math.com/articles/jmi-20-55.pdf#page=7). Visually verified printed statement. This is a proposed independent mathematical correction, not an author-endorsed or published corrigendum.

**Printed claim (restated):** Let f be positive (or nonnegative in the original convention) and (Mφ,G) h-convex, and h nonnegative, supermultiplicative and superadditive. For u,v in the source domain and 0<t≤s<1 define R_q = f(u)^h(1−q) f(v)^h(q) / f(Mφ(q,u,v)). Theorem 2.8 asserts R_s^h(t/s) ≤ R_t ≤ R_s^h((1−t)/(1−s)).

**Counterexample:** On the positive real interval take φ=identity, f≡1/4 and h(q)=q/2 on q≥0. Then h is nonnegative, nonzero, additive (hence superadditive), and supermultiplicative since ab/4≤ab/2 for a,b≥0. The geometric h-convex condition holds, because its right-hand side is (1/4)^(1/2)=1/2≥1/4 for every q∈[0,1]. Take u=1,v=2,t=s=1/2. Both ratios are 2; the proposed upper bound would be 2≤√2, a contradiction. This counterexample even satisfies strict positivity of f.

**Corrected sufficient conditions:** The Lean statements use arithmetic coordinates (φ=id), or a convex φ-coordinate interval J with the positively valued transformed function f; no additional abstract φ-generalization is asserted by the code. Add endpoint bounds f(u),f(v)≥1. Under the original superadditive/supermultiplicative conditions on h, the following pair is valid:
- R_s^h(t/s) ≤ R_t;
- R_t^h((1−s)/(1−t)) ≤ R_s.

Adding the reciprocal condition h(q)h(1/q)=1 for q>0 and nonnegativity of h recovers the original two-sided form under these stronger hypotheses. This condition is not implied by the source's hypotheses: supermultiplicativity gives the opposite comparison h(q)h(1/q)≤h(1). These are sufficient repairs, not an exhaustive characterization.

**Proof idea:** Take g=log f, so g is h-convex. Express the point with parameter t as the convex combination of u and the point at s with weight t/s. Apply h-convexity, then superadditivity and supermultiplicativity to the endpoint coefficients. Multiplying the coefficient inequalities requires g(u),g(v)≥0, which is precisely the additional endpoint condition. This yields h(t/s) log R_s≤log R_t. Interchanging the endpoints and complementing the parameters yields h((1−s)/(1−t)) log R_t≤log R_s. Exponentiation proves the pair. With the reciprocal condition, raising the second inequality to the nonnegative power h((1−t)/(1−s)) yields the desired upper inequality.

**Lean evidence:** [LahwateHConvexRatio.lean](LahwateHConvexRatio.lean), declarations counterexample, corrected and corrected_original_form; Lean 4.19.0, mathlib c44e0c8ee63ca166450922a373c7409c5d26b00b, strict warningAsError=true, exit 0, all three declarations depend only on propext, Classical.choice, Quot.sound. Source plus log accompany this note.

中文：原刊定理2.8在允许的参数 t=s=1/2 就能产生反例。取常值函数 f=1/4 和 h(q)=q/2，原假设均满足，但右侧变为 2≤√2。附加端点函数值不小于1，可严格证明修正后的一对幂不等式；再附加 h(q)h(1/q)=1，可以恢复原文两侧形式。这个修正是充分条件，不声称已刻画全部情形，也不代表原作者认可。

**Scope and correction search:** The Lean repair is explicitly for arithmetic coordinates, i.e. φ=id, or a transformed convex interval on which f is replaced by its composition with φ⁻¹. It does not independently formalize the existence/properties of a general inverse φ⁻¹; these coordinate assumptions are explicit. Since φ=id satisfies the source's general quasi-arithmetic setup, the counterexample refutes its universally quantified statement. On 2026-12-26 the web searched the exact DOI with "corrigendum erratum Lahwate" and the publisher's files.ele-math.com with "jmi-20-55 correction Lahwate"; results showed the original article and related publications, but no official correction was located. This is bounded evidence, not a worldwide exhaustive result.

No matching official correction surfaced in focused title, DOI and erratum/corrigendum searches on 2026-12-26.

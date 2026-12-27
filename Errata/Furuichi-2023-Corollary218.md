# Source-specific correction: uniform upper chord-gap estimate

**Primary publication.** S. Furuichi, N. Minculete, H. R. Moradi, Improvements of the weighted Hermite–Hadamard inequality and applications to mean inequality, Journal of Mathematical Inequalities 17(2) (2023), 779–797. [DOI 10.7153/jmi-2023-17-50](https://doi.org/10.7153/jmi-2023-17-50). [Corollary 2.18 p.792](https://files.ele-math.com/articles/jmi-17-50.pdf#page=14), [Theorem 2.17 pp.790–791](https://files.ele-math.com/articles/jmi-17-50.pdf#page=12). The publisher PDF was visually checked, including both printed coefficients and direction.

For clarity write D = [f(a)+f(b)]/2 − f((a+b)/2) and G = (1−ν)f(a)+ν f(b) − C_f,ν(a,b), where the source weighted integral C is
(1−ν)∫₀¹ f((1−νl)a+νl b)dl + ν∫₀¹ f((1−(1−ν)l)b+(1−ν)l a)dl.

**Printed Corollary 2.18** asserts D/2≤G≤3D/2 for each 0<ν<1 and convex f.

**Lower-bound counterexample.** On [1,2], choose f(x)=(x−1)², ν=1/10. Then D=1/4. The two normalized integrals in C equal 1/300 and 37/100, respectively; their weighted sum is 1/25. The chord value is 1/10, so G=3/50. In contrast D/2=1/8; 3/50<1/8. The function is convex and continuous, and the source integrals exist.

**Upper-bound counterexample.** On [1,2], choose f(1)=1 and f(x)=0 for 1<x≤2, ν=1/10. This endpoint-step function is convex on its domain: any proper interior convex combination has value zero unless all positive-weight endpoints equal 1. It is Riemann integrable (one discontinuity) and the source requires convexity and integrability, not continuity at the boundary. Each weighted integral is zero, because its integrand is zero except possibly at an endpoint. D=1/2, G=9/10, and 3D/2=3/4<9/10.

**Proposed corrected claim, proved.** Uniformly 0≤G≤2D. The preceding source Theorem 2.17 bounds G by 2D times integrals of weighted pointwise minima/maxima of barycentric coefficients. Each coefficient belongs to [0,1]; their weighted minima are nonnegative and maxima at most 1, and D≥0 by convexity. Integrating yields the corrected bounds. This is an independent valid repair, not a statement about optimal coefficients under extra regularity. The printed Cor.2.18 proof uses the maximum of its lower coefficient and the minimum of its upper coefficient; neither replacement can establish inequalities uniform in ν. Neither counterexample challenges Theorem 2.17 itself.

**中文说明。** 原推论写成 D/2≤G≤3D/2，对全部 ν 均成立，但两侧都存在反例。取正区间[1,2]、ν=0.1，二次函数给出 G=0.06<0.125=D/2；左端点为1、其余为0的凸函数给出 G=0.9>0.75=3D/2。正确的统一界为 0≤G≤2D；Lean 审核从原定理2.17的逐点 min/max 积分界推出该结论，并以实际区间积分核验反例。

**Verification status.** Independent mathematical reading and Lean check, not an official author/publisher corrigendum. As of 2026-12-27 UTC, title/DOI queries with corrigendum/erratum/correction located the original article but no official correction. No claim of exhaustive priority or author endorsement. Source PDF/images are not redistributed.


[Lean companion](FuruichiCorollary218Erratum.lean).

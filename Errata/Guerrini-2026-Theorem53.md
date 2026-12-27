# Independent correction of the optimal Berezin-bound parameter

**Source:** Luca Guerrini, V. Madhusudanan, Niranjan Kumar K A, Berezin radius inequalities via unified convexity approach: a general framework encompassing classical results, Journal of Mathematical Inequalities 20(3) (2026), 1015–1030. [DOI 10.7153/jmi-2026-20-60](https://doi.org/10.7153/jmi-2026-20-60). [Theorem 5.3, equation (7), printed p.1026 (PDF p.12)](https://files.ele-math.com/articles/jmi-20-60.pdf#page=12); [bound (3), Theorem 3.5, p.1020](https://files.ele-math.com/articles/jmi-20-60.pdf#page=6). The official PDF image of p.1026 was visually checked.

Let the fixed quantities be $M=\|f_1^4(|A|)+f_2^4(|A^*|)\|_{b,1}$, $N=\|f_1^2(|A|)+f_2^2(|A^*|)\|_{b,1}$, and $R=\operatorname{ber}(A)$. The source upper bound is $g(\kappa)=[\kappa M+(1-\kappa)RN]/2$, with $0\leq\kappa\leq1$. Eq. (7) asserts the minimizing parameter is $RN/(M+RN)$.

**Counterexample (one-dimensional RKHS, not merely arbitrary numbers).** On a one-point set, take the Hilbert space of all complex-valued functions with usual scalar inner product. Its unique normalized reproducing kernel is the constant 1. Let $A$ be the identity; thus $|A|=|A^*|=1$, its Berezin radius is 1, and the Berezin norm $\|\cdot\|_{b,1}$ of a scalar operator is its absolute scalar value. Choose the continuous nonnegative admissible functions $f_1(t)=2\sqrt t$, $f_2(t)=\sqrt t/2$ for $t\geq0$. Their product is $t$. Consequently

$$M=2^4+(1/2)^4=257/16,\qquad N=2^2+(1/2)^2=17/4,\quad R=1.$$

The printed parameter is $68/325$, strictly between 0 and 1. Since $M>RN$, the slope is strictly positive; $g(68/325)>g(0)$. Therefore the printed parameter does not minimize the stated bound.

**Corrected conclusion, fully proved for fixed parameters:** the minimizers on $[0,1]$ are $\{0\}$ if $M>RN$, $\{1\}$ if $M<RN$, and all of $[0,1]$ if $M=RN$. This follows by comparing $g(\kappa)-g(0)=\kappa(M-RN)/2$ and $g(\kappa)-g(1)=(1-\kappa)(RN-M)/2$. The Lean theorem establishes the complete iff for arbitrary real M,N,R; separate declarations verify the continuity, nonnegativity, product constraint of the explicit factor functions and exact numerical counterexample. Mathematical reduction to the scalar one-point RKHS is given here; no operator-theoretic functional calculus implementation is claimed.

**中文说明。** 定理5.3的式(7)试图求固定 $f_1,f_2,A$ 时的最优权重，然而右端随权重是仿射函数。取单点RKHS及恒等算子，再令 $f_1=2\sqrt t,f_2=\sqrt t/2$，源公式给出的 $68/325$ 严格劣于端点0。严格的修正版为：比较 $M$ 与 $RN$，若前者大则唯一最优解为0，若后者大则唯一最优解为1，相等时整个区间均为最优。Lean 完整证明了此三种情况及明确反例。

**Status:** independent source-specific formal correction, not an official corrigendum or an author-endorsed finding. Focused searches on 2026-12-27 UTC by DOI/title plus corrigendum/erratum/correction found the published article, no official correction. This result concerns only the fixed-bound parameter minimization in Theorem 5.3; other variational claims are not assessed. No copyright-protected source prose or images redistributed.

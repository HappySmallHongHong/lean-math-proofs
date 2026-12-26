# Witkowski (2015), Theorem 10.2 / Eq. (23): inconsistent sign

**Source.** Alfred Witkowski, *On Seiffert-like means*, Journal of Mathematical Inequalities 9(4) (2015), 1071–1092, [DOI 10.7153/jmi-09-83](https://doi.org/10.7153/jmi-09-83), [Theorem 10.2, equation (23), p. 1090](https://files.ele-math.com/articles/jmi-09-83.pdf#page=20).

**Local typographical error.** For positive unequal arguments, the middle expression as printed has an absolute numerator but a signed sine argument. At $x=1,y=2$, the sine argument is $-1/3$, in $(-\pi,0)$; its sine is negative and the numerator is positive. The displayed middle expression is therefore negative, whereas $A=3/2$ is positive. The printed lower inequality is false for this input. The original proof uses a positive parameter, so the intended inequality is consistent with a missing absolute-value sign or with the additional restriction $x>y$. This is a local sign error, not a claim that the surrounding results are invalid.

**Corrected proposition.** For $x,y>0$, define $C(x,y)=|x-y|/[2\sin(|x-y|/(x+y))]$ off the diagonal and $C(x,x)=x$. Off the diagonal, equivalently use the signed numerator and the signed sine argument: $(x-y)/[2\sin((x-y)/(x+y))]$. Then
$$
 A \le C \le \frac{6A^3}{5A^2+xy},\qquad A=(x+y)/2.
$$
Since $G^2=xy$, this preserves the original upper bound exactly.

**Proof.** Put $z=|x-y|/(x+y)$. Off the diagonal $0<z<1$, and $C=A z/\sin z$. The standard upper sine bound gives $\sin z\le z$. For the lower sine bound, the function $F(t)=\sin t-t+t^3/6$ is nondecreasing on $t\ge0$, since $F'(t)=\cos t-1+t^2/2\ge0$ by the cosine bound. Hence $F(z)\ge F(0)=0$, and $\sin z\ge z-z^3/6$. The denominators are positive, so
$$
1\le z/\sin z \le 6/(6-z^2).
$$
Using $z^2=(x-y)^2/(x+y)^2$ yields $6/(6-z^2)=6A^2/(5A^2+xy)$. Equality holds on the diagonal by the stated extension. Oddness of sine gives the signed-numerator equivalence.

**Lean verification.** [WitkowskiSineMeanSign.lean](WitkowskiSineMeanSign.lean) proves the exact sign counterexample, the signed-numerator equivalence and both corrected bounds for all positive inputs; it includes the stronger sine lower bound, not a numerical approximation. Standard Lean dependencies only. The note is separate from the counted main modules.

**Status.** Publisher's final printed page examined 2026-12-26; public title/DOI and theorem-number erratum searches did not locate a formal correction. The intended positive-parameter formula is inferable from the original proof; no claim of priority, author endorsement, or publisher confirmation.

# Jakšetić–Pečarić (2015), Theorem 5, Equation (9)

**Source:** Julije Jakšetić and Josip Pečarić, *Steffensen's inequality for positive measures*, Mathematical Inequalities & Applications 18(3) (2015), 1159–1170, [DOI 10.7153/mia-18-90](https://doi.org/10.7153/mia-18-90), [Theorem 5, Eq. (9), p. 1162](https://files.ele-math.com/articles/mia-18-90.pdf#page=4). The publisher PDF page was visually inspected: the measure interval in (9) is printed with the endpoints in the order `(b,b−λ]`, unlike the preceding Theorem 4.

**Exact counterexample.** Take $a=0,b=1,\lambda=1$, the positive finite unit point mass $\mu=\delta_1$, and constant functions $f=1,g=0$. The printed interval $(1,0]$ is empty, so the printed condition is $0\le0$, and all integrability and monotonicity hypotheses hold. But (6) would require $1\le0$ because the integration interval $(0,1]$ contains the unit atom.

**Correction.** Set $c=b-\lambda$ with $a\le c\le b$. For a finite positive measure on the interval, non-increasing nonnegative integrable $f$ and measurable $0\le g\le1$, the correct hypothesis is
$$
\mu((c,b])\le\int_{[a,b]}g\,d\mu.
$$
Then
$$
\int_{(c,b]}f\,d\mu\le\int_{[a,b]}fg\,d\mu.
$$

**Proof:** Put $I=1_{(c,b]}$ on $[a,b]$. For each $t\in[a,b]$, monotonicity and the bounds on $g$ imply
$$
 I(t)f(t)+ f(c)g(t)\le f(t)g(t)+f(c)I(t).
$$
For $t\le c$ this is $f(c)g(t)\le f(t)g(t)$; for $t>c$ it follows from $f(t)\le f(c)$ and $1-g(t)\ge0$. Integrate on $[a,b]$. Since $f(c)\ge0$, the corrected mass bound cancels the remaining scalar terms in the required direction. The proof does not require $f(c)>0$ as the printed proof line suggests.

**Formal scope:** [JakseticSteffensenInterval.lean](JakseticSteffensenInterval.lean) establishes the corrected inequality for arbitrary finite Borel measures on the real line restricted to $[a,b]$, with integrability assumptions on $f,g,fg$ explicitly stated, and the exact Dirac counterexample with all the printed hypotheses. This is a separate correction to (9), not the counted Theorem 4 study. The ordinary interval representation requires $c$ within $[a,b]$. The two endpoints in the printed Eq. (9) are the sole definite error recorded; the nonnegative rather than positive scalar proof condition is a clarification.

**Status:** Public title, DOI and theorem/erratum searches on 2026-12-26 found the source, but no official correction. This is an independently checked local typographical correction, not new mathematical research and not an assertion of author or publisher endorsement.

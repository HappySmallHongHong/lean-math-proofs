# Local derivative denominator correction: Sababheh–Furuichi–Moradi (2023)

Primary source: M. Sababheh, S. Furuichi, H. R. Moradi, *Improved matrix inequalities using radical convexity*, J. Math. Inequal. 17(1) (2023), 349–364, DOI [10.7153/jmi-2023-17-24](https://doi.org/10.7153/jmi-2023-17-24), [Remark 2.1, printed p.353 / PDF p.5](https://files.ele-math.com/articles/jmi-17-24.pdf#page=5). The displayed derivative was checked visually by two reviewers; an exact-title/DOI erratum/corrigendum search located no official corrigendum on 2026-12-26.

Let A=(1−t)x+t, B=(1−t)x²+t, and f_t(x)=A²/B. In the printed derivative the denominator is A². By the quotient rule, wherever B≠0, differentiation in t gives

```
∂_t f_t(x) = (x−1)² A ((1+x)t−x) / B².
```

For x=2,t=0, A=2 and B=4, so the derivative is −1/4, while the printed formula gives −1. On the paper's positive x and t∈[0,1], both A and B are positive, so the actual and printed derivative have the same signs. The local denominator error does not affect the argument's sign-based monotonicity/minimum conclusion, and is not a claim that the article's main theorem is false.

[Lean companion](SababhehRadicalDerivative.lean): verifies the correct derivative via HasDerivAt, evaluates the printed and corrected expressions exactly, and formally proves sign preservation. [Strict verification](VERIFICATION.txt). Not counted as a new main module; independent observations, no author contact or author-confirmed correction.

# Source-specific correction: truncated hypergeometric formula

**Primary publication.** M. G. Bin-Saad and B. M. Aown, Generalized class of bivariate Hermite and Laguerre polynomials, Journal of Classical Analysis 27(2) (2026), 209–226. [DOI 10.7153/jca-2026-27-15](https://doi.org/10.7153/jca-2026-27-15). [Eq. (10), p.211](https://files.ele-math.com/articles/jca-27-15.pdf#page=3); [Theorem 3, Eq. (26), p.213](https://files.ele-math.com/articles/jca-27-15.pdf#page=5). The publisher PDF was visually read to verify the summation limits and parameters, not merely OCR.

**Printed mathematical claim.** The source defines S as the sum over 0≤k≤min(m,n) of binomial(n+α,k) binomial(m+β,k) (−τ)^k x^(m−k)y^(n−k). Eq. (26) instead equates S with x^m y^n times the ordinary Gaussian hypergeometric function ₂F₁(−β−m,−α−n;1;−τ/(xy)).

**Counterexample.** Set m=n=0 and α=β=x=y=τ=1, satisfying α,β>0, and x,y≠0. Eq.(10) has only its k=0 summand and hence is 1. The ordinary ₂F₁(−1,−1;1;−1) has k=0 term 1 and k=1 term −1; all k≥2 terms vanish because (−1)_k contains a zero factor. Thus the actual infinite sum terminates with value 0. The equality fails, 1≠0. No convergence ambiguity or undefined denominator is involved.

**Proposed corrected claim, proved.** Retain the upper limit min(m,n) on the hypergeometric expansion:
  
S = x^m y^n Σ_{k=0}^{min(m,n)} [ (−β−m)_k (−α−n)_k / (k!)² ] (−τ/(xy))^k.

For x,y≠0 this follows termwise from (−a)_k=(−1)^k k! binomial(a,k), valid for the generalized binomial coefficient defined by the falling product. Lean proves the identity for every complex α,β,x,y,τ, m,n natural and x,y nonzero. This includes the source's real-parameter scope. The actual ordinary series in the counterexample is represented as a tsum, not as an arbitrarily chosen truncation. We do not claim a correction to the paper's other operational identities.

**中文说明。** 定义式(10)在 min(m,n) 处截断，而定理3的式(26)使用普通高斯超几何函数。取 m=n=0、α=β=x=y=τ=1，原定义为1，超几何级数恰有两项 1−1=0，因此不等。修正版明确保留相同截断上限；Lean 对任意复参数、非零 x,y 及自然数 m,n 给出逐项等价严格证明，并独立确认反例的级数尾项为零。

**Verification status.** Independent mathematical reading and Lean check, not an official author/publisher corrigendum. As of 2026-12-27 UTC, queries by title/DOI with corrigendum/erratum/correction and publisher issue page found the original article, not an official correction. No claim of exhaustive priority or author endorsement. The source PDF/images are not redistributed.


[Lean companion](BinSaadTruncatedHypergeomErratum.lean).

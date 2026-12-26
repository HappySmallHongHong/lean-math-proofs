# Discrete polarisation: the split property is non-strict at α=1

**Source:** J. G. Montalvo and M. Reynal-Querol, *Discrete Polarisation with an Application to the Determinants of Genocides*, The Economic Journal 118 (2008), 1835–1865, [DOI 10.1111/j.1468-0297.2008.02193.x](https://doi.org/10.1111/j.1468-0297.2008.02193.x). Published p.1840, Property 1b and Theorem 2, [published version PDF](https://citeseerx.ist.psu.edu/document?doi=34bdb3e5acccebe863aa63c0a4b5864d29b20a0f&repid=rep1&type=pdf#page=6); also the [authors' earlier working paper](https://jgmontalvo.com/wp/genocidesv3.pdf#page=8). Both versions' relevant printed pages were visually checked. The wording says the new polarisation is smaller, but permits the retained group to equal each newly split group; the theorem includes α=1. We found no formal erratum in title/DOI/proposition searches. The correction is independent, and limited to this mathematical comparison.

For the source measure D(α,k)=k Σ t^(1+α)(1−t), with nonnegative normalized group sizes summing to one and k>0, take α=1 and k=4. Retain a group of size 1/3; split the other group of size 2/3 into two groups each of size 1/3. Both distributions have D=8/9. All groups are positive, the partition has two parts, and retained size equals each part, so the original allowed equality in the premise yields equality, not a strict decrease.

## Corrected weak property, with the same threshold

For retained p and split sizes t_i≥0 summing to q=1−p, assume t_i≤p. Each t_i≤q as well. Thus (p−t_i)(q−t_i)≥0, i.e. t_i(1−t_i)≤pq. When α≥1, t_i^(α−1)≤q^(α−1) by monotonicity of nonnegative powers. Multiplying by t_i and combining these inequalities (with zero terms handled directly) gives
t_i^(1+α)(1−t_i)≤t_i q^α p.
Summing over all parts yields Σ t_i^(1+α)(1−t_i)≤q^(1+α)p, precisely the contribution of the original unsplit group. The retained group's contribution cancels; positive k preserves the order.

Conversely, for α<1 the same two-thirds split violates even the weak property: after subtracting the original index and cancelling the retained group, the difference at scale k=1 is (1/3)^(1+α)·(4−2^(1+α))/3, strictly positive. Therefore replacing the strict comparison by “no larger than” gives an exact iff with α≥1 (for all admissible finite splits of at least two parts). The proof also allows zero-size parts, while the necessity witness uses entirely positive sizes.

The [Lean companion](MontalvoReynalQuerolSplit.lean) checks the exact alpha-one rational counterexample, the item bound, arbitrary finite-list sum bound, weak splitting, failure for all α<1, the corrected iff, and invariance under positive scale. We do not treat the article's empirical conclusions as refuted by this local boundary issue.

中文：原文允许保留群体与分割后的群体大小相等，而 α=1 时三等分反例使指标保持不变。将严格减小改为不增大，原阈值 α≥1 恰好成立；给出任意有限分割的严格形式化证明。

# Meštrović (2024), broken seventh link in eight-means chain / 八项均值不等式链的第七项错误

Romeo Meštrović, *A Chain of Eight Inequalities Involving Means of Two Arguments*, The Teaching of Mathematics XXVII(1), 27–32 (2024), [DOI 10.57016/TM-XDVI2817](https://doi.org/10.57016/TM-XDVI2817), [publisher PDF p.27, Eq.(2), and p.28, Eq.(4)](https://www.teaching.matf.bg.ac.rs/vol/tm2713.pdf). The seventh link as printed is sqrt((Q²+H²)/2)≤(Q+G)/2 for all positive a,b, where H,G,A,Q are respectively the harmonic, geometric, arithmetic and quadratic means.

Counterexample a=1,b=100: G=10, Q²=10001/2 and Q<71. Thus (Q+G)/2<81/2<50, whereas sqrt((Q²+H²)/2)>50. Strict reversal refutes this link and hence the stated universal eight-link chain. It does not imply the other links are false.

Correct replacement for the failed upper bound: sqrt((Q²+H²)/2)≤A, equality iff a=b. In fact
A²−(Q²+H²)/2=ab(a−b)²/[2(a+b)²]≥0.
This verified replacement links the preceding bound to A, but does not assert that (Q+G)/2 and sqrt((Q²+H²)/2) have a fixed order or re-prove the rest of the original chain.

原文第七项声称 sqrt((Q²+H²)/2)≤(Q+G)/2 恒成立。取 a=1,b=100，右端小于40.5，左端大于50，故严格反例成立。正确的替代上界是算术平均数 A，且等号当且仅当 a=b；上面的平方差恒等式给出严格证据。此更正只涉及该错误环节，不对其余环节作未经验证的结论。

Formal companion: [MestrovicEightMeansBrokenLink.lean](MestrovicEightMeansBrokenLink.lean). Separate errata, not counted among main 10. The independently checked counterexample, gap and corrected upper bound do not claim to restore all eight links. This is not an author-confirmed or journal-issued erratum.

As of 26 December 2026, bounded searches for the DOI and paper title with correction/erratum terms did not locate a separately published correction. This is not exhaustive.

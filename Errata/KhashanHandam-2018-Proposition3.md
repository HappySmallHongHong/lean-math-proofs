# Verified source-level erratum (not an extra counted proposition)

**Publication:** Hani A. Khashan and Ali H. Handam, *(Weakly) n-nil cleanness of the ring Z_m*, Commun. Fac. Sci. Univ. Ank. Ser. A1 Math. Stat. **67**(2) (2018), 29–37; online August 25, 2017. DOI [10.1501/Commua1_0000000859](https://doi.org/10.1501/Commua1_0000000859). Official PDF [Definition 2 and Proposition 3, printed p.31](https://dergipark.org.tr/en/download/article-file/594409#page=3), [proof continuation p.32](https://dergipark.org.tr/en/download/article-file/594409#page=4). Both physical pages visually inspected in the actual downloaded PDF (SHA256 9ea0e2dba44c3759a8e49f4cef9586cbed3be2b63d4e023c4dd0d45838a2aaee). Checked 2026-12-27. Searches for DOI/title + erratum/corrigendum and exact proposition did not locate a published correction; we make no priority claim.

**Discrepancy.** Definition 2 requires each ring element r to be of the form u+v with u in 1±N(R) and v^m=1. Proposition 3 asserts, in addition to its valid forward implication, the converse when n is odd (n≥2), the ring is weakly n-nil-clean, and the principal right (or left) ideal of any nonunit has no nontrivial idempotent. Its proof on p.32 treats a unit as a contradiction, which is valid only when the element being decomposed is already a nonunit.

**Explicit counterexample.** Take R=Z/3Z and n=3. Every element is tripotent, so the ring is n-nil-clean, hence weakly n-nil-clean. The only nonunit is 0, and its principal ideals contain no nontrivial idempotents. The only nilpotent is 0. The purported nil 2-involution property applied to r=1 would therefore give 1=1+v and simultaneously v²=1. The first equation forces v=0, contradicting the second. This also satisfies the source's right-ideal and left-ideal alternatives, since the ring is commutative.

**Valid restricted converse.** Keeping the weak n-nil-clean and principal right-ideal assumptions, one may conclude the nil (n−1)-involution decomposition *for each nonunit a*, not for all ring elements. Set m=n−1 (positive and even). Absorb the sign of the n-potent term because n is odd and decompose a−1=q+t. Then t^{m+1}=t and q is nilpotent. Let p=t^m; it is idempotent and tp=t. The unit u=1+q satisfies a(1−p)=u(1−p), so the idempotent f=u(1−p)u⁻¹ belongs to aR. The right-ideal hypothesis gives f=0 or 1. If f=1 then p=0, t=0, and a=u is a unit, impossible. Thus f=0, p=1 and a=u+t with t^m=1. This is a proved corrected restriction; no claim that it restores an equivalence or is the authors' intended replacement. The original forward direction is valid by shifting a+1, and is also formalized.

**Lean verification.** `KhashanNilInvolutionErratum.lean` contains all three results:
`counterexample`, `corrected_nonunits`, and `original_forward`. The latter two
are generic noncommutative unital-ring results. Actual Lean4.19.0 strict exit 0;
`#print axioms` reports only standard axioms. No sorry, admit, native_decide, or
custom axioms. This file documents a correction, separate from the ten journal
mathematics modules. The independently verified Proposition 2 (finite weakly
n-nil-clean products) is unaffected.

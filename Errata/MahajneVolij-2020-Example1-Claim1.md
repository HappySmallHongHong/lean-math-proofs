# Mahajne–Volij (2020), Example 1 and Claim 1 Eq. (1)

**Source/version.** Muhammad Mahajne and Oscar Volij, *The individually acceptable choice correspondence*, Ben-Gurion University of the Negev, Monaster Center Discussion Paper No. 20-15 (December 2020; author manuscript dated 11 November 2020). [Source PDF, p.3 Example 1](https://www.bgu.ac.il/media/doebvcy5/2015.pdf#page=4) and [p.4 Claim 1 equation (1)](https://www.bgu.ac.il/media/doebvcy5/2015.pdf#page=5). Both exact pages visually examined. [Working paper catalog](https://www.bgu.ac.il/en/u/research-centers/monaster-center/working-papers/). This note concerns this working paper version, not an unverified journal edition.

## Example 1: the displayed pair of menus does not show a WARP violation

The displayed ordering is $a\succ b\succ c$, and the displayed menus are $A=\{a,b,c\}$ and $B=\{b,c\}$. Choosing the most preferred $\lfloor(|A|+1)/2\rfloor$ elements gives $D(A)=\{a,b\}$ and $D(B)=\{b\}$, as stated. However the common alternatives are $b,c$, and the only chosen common alternative in each menu is $b$. Thus both directions of the printed pair of menus satisfy the paper's WARP condition, so that pair does not witness the claimed failure.

**Correction:** keep $A$ and the ordering but take $B'=\{a,b\}$. Now $D(B')=\{a\}$, both $a,b$ are in both menus, and $b\in D(A)$, $a\in D(B')$, $b\notin D(B')$. That is a genuine WARP violation for the individually acceptable rule. The substantive assertion that IACC need not satisfy WARP remains true.

## Claim 1, equation (1): off-by-one index for even K

The proof labels the full menu with $K$ alternatives and writes its selected portion as the upper tail starting at $x_{\lfloor(K+1)/2\rfloor}$. For even $K=2k>0$, this tail contains $k+1$ rather than the required $k$ elements. The corrected start index is $K-\lfloor(K+1)/2\rfloor+1$. The tail then contains the prescribed median number for every positive $K$, and for $K>1$ it is nonempty and strictly smaller than $K$, supporting the stated induction step. Relabeling the chosen elements and restricting to that corrected set leaves the intended argument unchanged. This is a local indexing correction, not a refutation of Claim 1 or Theorem 1.

**Lean companion:** [MahajneVolijChoiceCorrections.lean](MahajneVolijChoiceCorrections.lean) verifies the general even-tail discrepancy, corrected exact cardinality and proper nonempty induction subset, and the original and corrected WARP examples in the exact 3-element rank model, including the median count and subset property for every finite menu in that model. Six reported declarations compile strictly using standard dependencies only. The proof model labels the most-preferred item 0. These are two distinct local source defects, one companion, and no extra counted main module.

**Status:** bounded title and version searches on 2026-12-26 found the original institution-hosted discussion paper, not a formal correction or independently verified final journal edition. No claim of author acknowledgment or research priority.

# Badawi (2016), Section 2 opening sentence — missing qualifier

Primary source: Ayman Badawi, On weakly semiprime ideals of commutative rings, DOI 10.1007/s13366-016-0283-9. Author-hosted Springer personal copy [PDF page 2](https://www.ayman-badawi.com/2016%20%20publications/AS%20in%20printII%20%20On%20weakly%20semiprime%20ideals%20of%20commutative%20rings.pdf#page=2), visually confirmed.

At the start of Section 2, the printed claim says that every weakly prime ideal is semiprime. The introduction on the same page correctly says weakly semiprime. This is an isolated missing qualifier, not a substantive mistake in the surrounding research.

The zero ideal in Z/4Z is proper and weakly prime (no nonzero product belongs to it). It is not semiprime since 2²=0 but 2≠0. Thus the unqualified printed claim is false. The corrected implication to weakly semiprime follows by applying weak primality to a·a. Both statements are exactly proved in the standalone Lean companion BadawiWeakPrimeSemiprimeTypo.lean, two strict declaration audits. Independent observation, not author-confirmed.

中文：第2节首句漏了“weakly”。Z/4Z 的零理想弱素但非半素（2²=0 而2≠0），正确结论是弱素理想必为弱半素理想。引言同页已经正确表述，故按局部文字笔误处理。


[Lean companion](BadawiWeakPrimeSemiprimeTypo.lean).

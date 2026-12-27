# Source correction — On weakly semiprime ideals of commutative rings, Theorem 2.6

Primary author-hosted Springer personal copy (published online 11 Jan 2016, DOI 10.1007/s13366-016-0283-9), visually verified PDF page 3, Theorem 2.6: https://www.ayman-badawi.com/2016%20%20publications/AS%20in%20printII%20%20On%20weakly%20semiprime%20ideals%20of%20commutative%20rings.pdf#page=3 . Source is the author-hosted published personal copy; no claim that a later version is unchanged. 
The printed theorem assumes a proper ideal and either characteristic 2 or 2 not a zero-divisor. It asserts equivalence between weakly semiprime but not semiprime, and the property x² ∈ I ⇒ x² = 0. The latter does not exclude semiprime ideals. Take R = ℚ, I = 0: the property is automatic by membership, the ideal is semiprime by absence of nonzero nilpotents, 2 is regular, and I is proper. Thus the reverse implication is false as printed.

The forward implication is verified under exactly the stated alternatives (characteristic 2 or multiplication by 2 injective at zero). For the reverse, add an explicit unbreakable-zero witness a² = 0, (a
otin I). Then the printed square-vanishing property plus that witness is equivalent to weakly semiprime but not semiprime. 
Lean: main module BadawiWeaklySemiprimeIdeal, declarations `printed_reverse_counterexample` and `corrected_equiv` (plus `shifted`, `square_all`). Source definitions and corrected implication are checked, not simply numerical tests. No claim of author confirmation.

中文：定理2.6反向缺少“非半素”的见证条件。域 Q 的零理想是反例：原式右边成立，但零理想是半素。补充存在平方为零、但不属于 I 的元素，修正等价成立并有 Lean 严格证明。只指出该局部错误，不否定全文，也不代表已获作者确认。


[Checked main module](../LeanMathProofs/Batch19/BadawiWeaklySemiprimeIdeal.lean). This correction links to the already-counted main module and is not counted twice.

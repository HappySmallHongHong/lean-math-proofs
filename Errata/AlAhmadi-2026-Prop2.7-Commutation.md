# A counterexample to AlAhmadi (2026), Proposition 2.7(2)

Primary source: Aydah Mohammed Ayed AlAhmadi, *Exploring toral [m,C]-isometries in the context of several operators theory*, Journal of Mathematical Inequalities 20(3), 869–884, DOI [10.7153/jmi-2026-20-52](https://doi.org/10.7153/jmi-2026-20-52). The publisher PDF was inspected visually on pp.871, 872, 874: [Eq (1.8)](https://files.ele-math.com/articles/jmi-20-52.pdf#page=3), [Eq (2.1)](https://files.ele-math.com/articles/jmi-20-52.pdf#page=4), [Proposition 2.7(2)](https://files.ele-math.com/articles/jmi-20-52.pdf#page=6).

The printed assertion is that if every W_k commutes with conjugation C, being toral [m,C]-isometric is equivalent to being an ordinary toral m-isometry. The former uses summands C W^α C W^α and the latter uses W^{*α}W^α. The claim fails already for d=m=1: use standard conjugation on complex two-dimensional Euclidean space and the real matrix W=[[1,1],[0,−1]]. Since W is real, it commutes with C. Moreover W²=I, so CWCW=I. But W*W=[[1,1],[1,2]]≠I, so it is not an ordinary isometry.

A sufficient modification is to require C W_k C=W_k* (complex symmetry with respect to C), rather than merely CW_k=W_k C. Under commuting W_k, both corresponding monomials coincide, thus all defect polynomials coincide. The companion contains the exact d=m=1 counterexample and the general m, d=1 version of the sufficient repair; it does not claim a Lean proof of all tuple dimensions. This is an independent correction proposal, not author-approved.

Search 2026-12-27 for DOI + 'erratum correction corrigendum Proposition 2.7' found no official correction in indexed results; absence is bounded.

中文：原文把“与共轭算子可交换”当作带共轭的 toral [m,C] 等距性与通常 toral m 等距性的充分等价条件。取一维算子组（d=m=1）但底层空间为 C²，W 为实矩阵 [[1,1],[0,−1]]，标准复共轭与 W 可交换且 W²=I，因此前者成立；但 W*W 不等于 I，后者不成立。改用 C W_k C=W_k* 是充分修正条件；独立 Lean 伴随证明覆盖反例及单算子任意 m 的修正版，不冒称作者确认或验证全部高维情形。


[Standalone Lean companion](AlAhmadiToralCommutationCounterexample.lean), actual strict compiler EXIT=0. Not counted as a main module.

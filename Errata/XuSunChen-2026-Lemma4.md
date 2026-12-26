# Independent erratum note / 独立勘误说明

**Type / 类型:** minor typographical endpoint correction / 低严重度区间端点笔误。This is an independently checked observation, not an author-issued or author-confirmed erratum. 本条并非原作者发布或确认的勘误。

**Source / 出处:** S.-W. Xu, J.-L. Sun and C.-P. Chen, *New Shafer-Fink type inequalities for inverse trigonometric, inverse hyperbolic and arc lemniscate functions*, Applicable Analysis and Discrete Mathematics (2026 online-first), Lemma 4, p. 5, [publisher-hosted paper](https://doiserbia.nb.rs/img/doi/1452-8630/2026%20OnLine-First/1452-86302600010X.pdf#page=5). (The accessible online-first PDF carries a placeholder DOI; the exact source is linked instead.)

## Published statement / 原发表命题

For
\[
G(t)=5t^{43}-218t^{30}+720t^{17}-455t^{13}-52,
\]
Lemma 4 says that the function “is negative on [0,1]” and that \(G(1)=0\). The strict negativity on the closed interval and the endpoint equality cannot both hold.

原文同时断言 \(G\) 在闭区间 \([0,1]\) 上严格为负以及 \(G(1)=0\)，两者在右端点矛盾。

## Counterexample / 反例

\(t=1\) belongs to \([0,1]\), but \(G(1)=5-218+720-455-52=0\), not negative. This endpoint value is independently proved in Lean by `XuShaferFinkLemma4.endpoint`.

取 \(t=1\)，多项式值为零而非负数；Lean 已证明端点等式。

## Corrected statement and proof / 修正命题及证明

\[
\forall t\in[0,1),\ G(t)<0,\qquad G(1)=0.
\]
Equivalently, \(G(t)\le 0\) on \([0,1]\), with equality exactly at \(t=1\). The subsequent argument in the paper applies Lemma 4 only for \(0<u<1\), so this correction does not itself undermine that application.

改为右端开区间 \([0,1)\) 上严格负，同时右端点值为零。在原文随后应用中，辅助变量属于 \((0,1)\)，因此此笔误修正本身不影响该处应用。

Formal proof / 形式化证明: [`LeanMathProofs/Batch04/XuShaferFinkLemma4.lean`](../LeanMathProofs/Batch04/XuShaferFinkLemma4.lean), declarations `solution` (strict inequality) and `endpoint` (exact counterexample/equality). Both were previously checked in Batch 04 with Lean 4.19 and standard logical axioms only; no `sorry`, no user-added axiom. Proven by polynomial factorization and inequalities, independently of the paper's Sturm method.

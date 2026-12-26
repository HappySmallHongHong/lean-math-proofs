# Affine oriented singquandle and bondle examples: missing parameter conditions

**Source:** *Coloring Invariant for Topological Circuits in Folded Linear Chains*, Symmetry 13(6), 919 (2021), DOI [10.3390/sym13060919](https://doi.org/10.3390/sym13060919), [publisher's original HTML, §3 Definitions 2–3, Examples 1–2](https://www.mdpi.com/2073-8994/13/6/919). Published equations and examples were checked independently. The following local discrepancies concern the two affine examples, not the topological invariant or other parts of the article.

## Example 1: arbitrary coefficients are not always allowed

The source claims that for invertible α modulo n and arbitrary β,γ, the operations x*y=αx+(1−α)y, R₁(x,y)=βx+γy, R₂(x,y)=αγx+(β+γ−αγ)y satisfy all five oriented singquandle identities.

Counterexample: work in Z/5Z, set α=2, β=γ=0, and take x=0, y=1, z=0 in identity (1). Both R₁ and R₂ are zero operations. Its left side is 0*1=4, but its right side is 0. The affine quandle itself is valid because α=2 is invertible.

**Exact field-scope correction:** the five identities hold if and only if (α−1)(β+γ−1)=0, assuming α≠0 in a field. Evaluate (1) at the same (0,1,0) to see necessity. For sufficiency, either α=1, making the quandle trivial, or β+γ=1, in which case all five identities follow by algebra. In particular, for nontrivial affine quandle parameter α≠1, β+γ=1 is necessary and sufficient. The main module gives a nontrivial concrete model and checks the full bondle axioms when R₃(x,y)=x.

**Prior mathematical provenance:** the cited original [arXiv:2009.07950, Lemma 4.2](https://arxiv.org/pdf/2009.07950) likewise omits the condition from its statement while explicitly imposing the product condition in its proof. [arXiv:2612.24216v1, Example 4.2](https://arxiv.org/html/2612.24216v1) explicitly gives the corrected product condition in the modular setting. Thus the condition is not claimed as a new mathematical discovery; our contribution here is the local source correspondence, counterexample, and machine-checked field-scope iff. We do not claim to have formalized the arbitrary composite modulus case.

## Example 2: the trivial affine quandle must be included

The source takes n odd, n≥3, α invertible, and R₃(x,y)=m x+(1−m)y. It asserts identities (6)–(9) hold exactly when m(m−1)=0 modulo n. This misses the permitted α=1 trivial quandle. In Z/5Z take α=1, m=2: all four identities hold for any R₃ on a trivial quandle, yet m(m−1)=2≠0.

**Exact field-scope correction:** for α≠0 the four identities hold if and only if (α−1)m(m−1)=0. The first three identities hold identically for arbitrary α,m; the left minus right of (9) is (α−1)m(m−1)(x−y)/α. Necessity follows by setting x=1,y=0 and multiplying by nonzero α. Sufficiency follows by substitution. Hence for α≠1 the source condition is exactly right in the field case; when α=1 no restriction on m is needed. The cited prior [Knot theory for proteins: Gauss codes, quandles and bondles, DOI 10.1007/s10910-020-01151-0](https://doi.org/10.1007/s10910-020-01151-0) also states the unrestricted iff in Lemma 6.5, as checked in publicly accessible mirrored text. This note targets the 2021 published example; we do not claim inspection of the original publisher's typeset version of that earlier paper.

**Lean evidence:** [OrientedBondle.lean](../LeanMathProofs/Batch11/OrientedBondle.lean) verifies both modular counterexamples (example1Fails, example2Model, example2Fails), the corrected sufficient field model, and the abstract axioms. [BondleAffineConditions.lean](BondleAffineConditions.lean) verifies the exact field conditions (sing_iff, bond_iff, bond_difference, sing_nontrivial, bond_nontrivial) independently. The single companion and the already-counted main module are not counted again. These two local issues are separately indexed. No claim of official author agreement, priority or a correction of unrelated results is made.

中文：例1误称任意 β、γ 都能构成定向奇异拟群；在域上 α≠0 时，准确条件为 (α−1)(β+γ−1)=0。例2漏掉 α=1 的平凡拟群，准确域条件为 (α−1)m(m−1)=0。两处均有模5反例、精确域条件和 Lean 证明。例1 修正条件已见原引用证明和后续文献，故不是新发现；不声称处理所有合数模数或发表官方勘误。

Focused title and DOI searches with correction/corrigendum terms on 2026-12-26 did not locate an official correction to the 2021 article; the corrected mathematical condition in the later singquandle preprint is expressly credited above.

# Yiarayong–Wachirawongsakorn (2018), Theorem 12 Eq. (29)

**Source:** Pairote Yiarayong and Piyada Wachirawongsakorn, *A new generalization of BE-algebras*, Heliyon 4(10) (2018), e00863, [DOI 10.1016/j.heliyon.2018.e00863](https://doi.org/10.1016/j.heliyon.2018.e00863). [Definition 6, Eq. (22)–(23)](https://pmc.ncbi.nlm.nih.gov/articles/PMC6197410/) and [Theorem 12, Eq. (29), p.13](https://pmc.ncbi.nlm.nih.gov/articles/PMC6197410/pdf/#page=13). The printed equation was visually corroborated in the [full published PDF copy](https://fs.unm.edu/SN/ANewGeneralizationOfBEAlgebras.pdf#page=13).

Definition 6 requires $\mu(1)\ge\mu(x)$ and $\mu(v)\ge\min(\mu(u*v),\mu(u))$ for all $u,v$, for a fuzzy membership function $\mu:X\to[0,1]$. Theorem 12 claims equivalence with the same first condition and the printed inequality
$$
 \mu(y*z)\ge\min(\mu(x*(y*z)),\mu(y)).
$$
The use of $\mu(y)$ rather than $\mu(x)$ is not consistent with the definition.

**Exact counterexample to the printed forward implication.** In the two-element Boolean algebra with material implication ($x*y=\neg x\lor y$), distinguished element $1$, both PSRU laws and left identity hold. Take the crisp membership $\mu(0)=0,\mu(1)=1$, which satisfies Definition 6. For $x=0,y=1,z=0$, $y*z=0$, $x*(y*z)=1$ and $\mu(y)=1$. Eq. (29) would require $0\ge1$.

**Corrected proposition.** Replace $\mu(y)$ by $\mu(x)$ on the right in Eq. (29). The two conditions are then equivalent to Definition 6. Forward direction: apply Definition 6 to $u=x,v=y*z$. Reverse direction: specialize $y=1$, use left identity $1*z=z$, and obtain the defining inequality for $u=x,v=z$. The common first condition is unchanged. This proof establishes the correction for every PSRU-algebra with left identity and arbitrary valid membership functions.

**Lean:** [PSRUFuzzyFilterVariable.lean](PSRUFuzzyFilterVariable.lean) proves the corrected equivalence under explicit structural assumptions and a fully verified Boolean countermodel satisfying all original fuzzy-filter hypotheses, including membership values in $[0,1]$. Five dependency reports are standard-only. This is independent of the Example 2 constant-label correction and is not counted as a new main module.

**Status:** Eq. (29) verified on the article's p.13 page image and public article text. A title/DOI erratum search on 2026-12-26 did not locate an official correction. No author or publisher endorsement is implied.

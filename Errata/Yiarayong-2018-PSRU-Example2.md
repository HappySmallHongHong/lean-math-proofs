# Yiarayong–Wachirawongsakorn (2018), PSRU Example 2: distinguished constant

**Source.** Pairote Yiarayong and Piyada Wachirawongsakorn, *A new generalization of BE-algebras*, Heliyon 4(10) (2018), e00863, [DOI 10.1016/j.heliyon.2018.e00863](https://doi.org/10.1016/j.heliyon.2018.e00863), [publisher text preserved in PMC](https://pmc.ncbi.nlm.nih.gov/articles/PMC6197410/), Definition 1, Example 2, Eq. (7) and (8), printed pp. 3–4.

The PSRU axioms for a binary operation $*$ and distinguished element $e$ require $x*e=e$ and $x*(y*z)=y*(x*z)$. Example 2 defines $x*y=y/x$ for nonzero arguments, and $0$ otherwise. Immediately after Eq. (7), the printed example declares that the structure with distinguished real number $1$ is PSRU. This is false: $2*1=1/2\ne1$ (also $0*1=0$). The paper itself switches to the distinguished constant $0$ in the final sentence after Eq. (8), giving evidence of a local constant-label error.

**Correction:** keep the operation exactly as stated and use the distinguished real number $0$. In a total field with $y/0=0$, the formula is simply $x*y=y/x$. The right-constant law follows from $0/x=0$; the exchange law follows for all real inputs by writing division as multiplication by inverses and using commutativity. Moreover, $e=0$ is the only possible distinguished constant, because $0*e=0$ for every $e$. This structure is not a BE-algebra with distinguished $0$, since $2*2=1\ne0$. Thus the intended strict generalization example is valid after the correction.

**Lean verification:** [PSRUExampleDivision.lean](PSRUExampleDivision.lean) proves the original operation equals total division, the exact right-constant counterexample, corrected PSRU laws, uniqueness of the distinguished constant and non-BE witness, all with standard Lean dependencies. No extra counted main module.

**Status:** primary article text and printed page copies inspected 2026-12-26; public title/erratum search did not identify an official correction. We credit the source's own later use of $0$ and do not claim a new mathematical discovery or author/publisher endorsement.

# Independent local proof correction: Tang–Ji–Wang, Theorem 1, endpoint (p=1)

**Source:** Li Tang, Donghai Ji and Xiaomei Wang, *On a generalized Jordan–von Neumann type constant and normal structure*, Mathematical Inequalities & Applications 27(2) (2024), 347–359, [DOI 10.7153/mia-2024-27-25](https://doi.org/10.7153/mia-2024-27-25). [Publisher original p.350 (PDF p.4)](https://files.ele-math.com/articles/mia-27-25.pdf#page=4), [p.351 (PDF p.5)](https://files.ele-math.com/articles/mia-27-25.pdf#page=5). Both pages visually inspected from the publisher PDF on 2026-12-27. Printed theorem explicitly allows 1 ≤ p < ∞. In its proof (2), the function below is said to be “strictly increasing on [0,2]” and attain its maximum at a = 2.

    Lₚ(a) = (a+2)^p / [2^(p−2) (2^p+a^p)].

The endpoint claim is false as stated. When p = 1 and a ∈ [0,2] (indeed for all a ≥ 0), the denominator is (2+a)/2 > 0, and therefore

    L₁(a) = (a+2) / [(2+a)/2] = 2.

In particular L₁(0) = L₁(2) = 2 despite 0 < 2. At p = 1, the correct assertion is nondecreasing, and every point in the interval maximizes the function. This is a local wording/proof correction, not a counterexample to Theorem 1. The endpoint and the full theorem's saturation conclusion remain valid from the test vector at a = 2 and inclusion of the admissible sets as a grows; no strict monotonicity premise is needed for that argument. The independent main theorem formalization in `journal_analysis/TangPowerMinNormConstant.lean` was strictly verified separately; it is not altered by this correction. We make no claim here about the separate proof of strict increase for p > 1.

The separate Lean file proves the exact real-power expression is constant at p = 1, `MonotoneOn` on [0,2], explicit failure of `StrictMonoOn` using 0 and 2, and that every point maximizes it. No additional axioms, incomplete proof, empirical assertion, or alteration of the original statement.

## Correction search
2026-12-27: publisher issue listing [MIA 27(2)](https://mia.ele-math.com/volume/27/issue/2) shows article 27-25. Indexed source-specific searches: exact DOI + corrigendum/erratum/correction; exact title + correction; author names + article ID; title/strictly increasing/p=1 + correction and Lean. Results located the source article and unrelated material; no official publisher/authors' correction or exact public Lean correction was located in this bounded search. This work is an **independent local correction**, not an official corrigendum or worldwide novelty claim.

The rendered source pages are internal verification evidence, not proposed redistributable deliverables; use the official publisher links when publishing this note.


[Lean companion](TangTheorem1EndpointMonotonicity.lean).

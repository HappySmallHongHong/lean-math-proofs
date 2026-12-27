# Quesada: local inconsistency in the inspected author manuscript

A. Quesada, *Axiomatics for the Hirsch index and the Egghe index*, Journal of Informetrics 5 (2011) 476–480, DOI [10.1016/j.joi.2011.01.009](https://doi.org/10.1016/j.joi.2011.01.009); [author manuscript](https://gandalf.fee.urv.cat/professors/AntonioQuesada/168.5.pdf), dated November 11, 2010. The source-indexed manuscript pages 3, 5, 8–9 specify nonnegative sorted citation vectors (including empty), integer-part averages, zero-padded addition, and U′, S, AM and SM. The published final full text was not independently accessible; the claim here concerns the inspected manuscript.

**Prior criticism:** Bouyssou and Marchant, *An axiomatic approach to bibliometric rankings and indices*, Remark 25, [author manuscript p.48 / PDF p.52](https://users.ugent.be/~tmarchan/hIndex.pdf#page=52), already identified failure of Quesada's subadditivity and concluded Propositions 3.7–3.8 incorrect. We credit this earlier criticism. The accompanying original Lean encoding gives a smaller concrete counterexample and an independently checked finite contradiction from the four restricted printed laws. It makes no priority claim.

- Capped Egghe g-index: g([4])=1, g([0,0])=0, g([4,0])=2; zero-padded addition violates S. In the last list, g=2 does not imply each top citation is at least 2, which also refutes the manuscript's local assertion in Lemma 3.5.
- The four laws have no simultaneous natural-valued model under their published manuscript domain and padding convention. U′ gives f([4])≤1 and f([1,1,1])≤1. SM gives f([0,0])<f([1,1,1]), so f([0,0])=0; SM applied to the empty vector, [1], and [2,2] gives f([2,2])≥2. AM gives f([4,0])≥2; S gives f([4,0])≤f([4])+f([0,0])≤1. Contradiction.
- Any repaired characterization must alter at least one law or the domain/padding convention. We do not assert that changing a single law suffices, or offer an unproved replacement characterization.

[Lean companion](QuesadaEggheAxiomConflict.lean) proves the contradiction, the two concrete observations, and was individually compiled under strict checks. This is a separate correction, not a counted main item.

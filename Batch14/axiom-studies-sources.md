# Batch14 specialized axiom-system studies — seven accepted modules by this worker

Axioms are structure assumptions, not asserted as new logical axioms. The source-defined or explicitly scoped specialization is formalized independently; each has at least one derived conclusion and checked nonempty model. We do not claim first-ever proofs or unrestricted characterizations of source theorems. Excluded and held candidates are described separately; only final accepted files count.

| Module | Primary reference and precise scope | Proved consequence; model |
|---|---|---|
| BayesianInfluenceCentrality | Chen–Teng–Zhang, [A Systematic Framework and Characterization of Influence-Based Network Centrality](https://arxiv.org/pdf/1810.09981#page=11), Ax.3.1–3.2 and Thm.3.2. Two-vertex influence profiles, deterministic graph corners and out-neighbor centrality. | `corners`, `uniqueness`: affine Bayesian mixing and conformity force both activation scores exactly; coordinate model. |
| InvexConditionC | Noor et al., [Generalized Preinvex Functions (2020)](https://www.math.nthu.edu.tw/~amen/2020/AMEN-190424.pdf#page=2), p.237 Def.1 and Condition C, real-line specialization. | `selfZero`, `pathDifferenceOrdered`, `pathDifference`: full two-parameter path difference identity; concrete nonconvex domain (-∞,0] ∪ [1,∞) with nonzero piecewise directions. |
| OrdinalBanzhafRanking | Khani–Moretti–Öztürk, [An Ordinal Banzhaf Index for Social Ranking](https://ijcai.org/proceedings/2019/0054.pdf#page=4), Defs.3–5 and Thm.1; strict two-player specialization, count equivalent to positive/negative contributions. | `equalCountsTie` and swap-score identity; concrete positive marginal count total preorder, not full general uniqueness theorem. |
| StatusQuoChoice | Masatlioglu–Ok, [Rational choice with status quo bias](https://www.econweb.umd.edu/~masatlioglu/SQB.pdf#page=6), JET121 (2005), §§2.1–2.2, α/β/D/SQI/SQB and Lemma1. Finite menu, optional designated status. | `antisymmetry`, `transitive` for pairwise revealed comparison; model retains designated status and otherwise selects maximal alternative. |
| TaskOrientedNegotiation | Zhang, [Axiomatic Characterization of Task Oriented Negotiation](https://ijcai.org/proceedings/2009/0069.pdf), Def.1, §3, Thm.1; two-person cost-equivalence quotient, all-or-nothing randomized segment; workload balance over all feasible costs. | `efficient`, `uniqueCostPair`: sum equals joint cost and both costs uniquely prescribed; shared one-task model, half costs. |
| TokenMedium | Ovchinnikov, [A Primer on Media Theory](https://upcommons.upc.edu/bitstream/handle/2099/10602/04_Ovchi.pdf%3Bsequence%3D1#page=3), §§2–3, M1/M2 and elementary reversal lemmas. | `uniqueToken`, reverse-pair vacuity results; Bool setter transformations with distinct nonidentity mutually reversed tokens, explicit effective return pairing. |
| TreeLocationRule | Foster–Vohra, [An Axiomatic Characterization of a Class of Locations in Tree Networks](https://faculty.wharton.upenn.edu/wp-content/uploads/2012/04/Axiomatic-characterization.pdf#page=3), pp348–349; two-customer path restrictions U/TI/CS/CN/PM, label reversal. | `replication`: positive integer replication preserves location; weighted mean distance d*b/(a+b) concrete. |

Three separately screened, strictly checked replacements are included, not in addition to excluded candidates: [OrdinalFairAssignment](axiom-ordinal-fairness-source.md), [ZolotarevIdealMetric](axiom-zolotarev-source.md) (strengthened arbitrary positive real order, finite-valued separating compound metrics), and [DembowskiSemiaffinePlane](axiom-semiaffine-source.md). No separate count for source error companions. In particular, Marcus contextual-grammar framework was found previously formalized and removed; the *specific* printed Proposition 3 correction remains a companion only. The source correction distinguishes a b^n for n≥1 (target) and n≥0 (printed construction); separately printed Prop.4 generates a^n b^n for n≥1, which is correct. See [exclusion notes](axiom-excluded.md) for precise prior art.

Verification: Lean 4.19.0, mathlib c44e0c8ee63ca166450922a373c7409c5d26b00b, each module `lake env lean -DwarningAsError=true ABS_FILE`. All seven returned 0; #print axioms standard dependencies only. No custom global axiom, native_decide, or admitted proof. See [strict verification and hashes](VERIFICATION.txt) for the exact accepted files.

## Other accepted source-defined studies

- [Four specialized algebra and order frameworks](axiom-algebra-sources.md).
- [Four geometry and incidence frameworks](axiom-geometry-sources.md); [screening](axiom-geometry-novelty.md).
- [Two additional specialized ring frameworks](axiom-number-sources.md).
- [Public candidate search](axiom-public-screen.md), [pinned local corpus screen](axiom-local-screen.md), [conservative exclusions](axiom-excluded.md).

Total: 7 + 3 replacements + 4 algebra + 4 geometry + 2 rings = 20 accepted specialized studies.

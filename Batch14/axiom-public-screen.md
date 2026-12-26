# Bounded public prior-art screening

Searches targeted each module's exact framework name, alternate spelling, author, and terms Lean/Lean4/theorem formalization/GitHub/Pith. Reviewer independently supplemented exact title/name, source text, public Lean project documentation, and baseline checks. Search date: Batch14 run, Dec 26 2026. Results establish only what the inspected public searches found, not universal absence or copyright attribution. We do not count formalizing known source axiom systems as proving axioms themselves.

| Accepted module | Targeted named/alias search and inspected related context |
|---|---|
| BayesianInfluenceCentrality | "bayesian centrality" OR "influence-based network centrality" Lean theorem formalization GitHub Pith. Pith paper [1810.09981](https://pith.science/paper/1810.09981) gives literature content, no matching public Lean implementation surfaced. Prior Batch13 CondorcetDistanceCentrality is different (distance-based comparisons, no stochastic influence mixing). |
| InvexConditionC | "invex" "Lean" preinvex formalization github; "Mohan Neogy" "Condition C" Lean. Mathematical articles, no matching Lean definition found. Source independently corrected to exact Noor et al. real-line orientation; prior general convexity libraries not invex condition. |
| OrdinalBanzhafRanking | "ordinal Banzhaf" Lean theorem GitHub Pith; ordinal contribution, coalition anonymity, ordinal ranking. [R socialranking package](https://rdrr.io/cran/socialranking/f/vignettes/socialranking.Rmd) is not Lean. Prior Grabisch interaction and Shapley values are cardinal, not strict ordinal coalition comparison. |
| StatusQuoChoice | "status quo bias" lean theorem, Masatlioglu Ok, SQI/SQB choice correspondence. Literature hits no matching Lean class; earlier LimitedAttentionChoice shares author but has a different choice mechanism/axioms. |
| TaskOrientedNegotiation | "task oriented negotiation" Lean formalization theorem GitHub, workload balance. IJCAI papers, no exact public Lean cost quotient or balancing axioms surfaced. |
| TokenMedium | "token medium" "Lean" media theory formalization, Falmagne Ovchinnikov medium tokens. Unrelated communication media false positives, no exact Lean named axiomatic system found. |
| TreeLocationRule | "tree location" "Foster" "Vohra" Lean formalization, population monotonicity tree network. Mathematical source only; no matching Lean location-rule axiom system found. |

**Late exclusions supersede earlier negative checks:** CslibFrontier exact documented declarations for random context and Marcus contextual grammars; Pith's metric algebra and free quantitative term presentation strong related prior; approximation schemes exact Lean. See excluded/README.md, with links. Zolotarev compound order-one reserve not counted by this worker because normed-space overlap. No claim these names are globally absent; prior screens are bounded.

Local alias search in LOCAL_SCREEN.md includes all initially considered candidates and public-prescreen exclusions. TreeLocationRule's baseline hit is the newly staged Batch14 file, not older baseline; StatusQuoChoice's earlier author-name-only hit is a distinct system. QuantitativeAlgebra is excluded conservatively regardless of local Workbook hits.

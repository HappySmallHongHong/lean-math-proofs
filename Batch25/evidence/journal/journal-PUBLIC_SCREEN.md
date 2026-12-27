# Public prior-art screen (bounded, 2026-12-27)

Primary sources are Journal of Integer Sequences (JIS) volume 28, 2025. Journal PDF article numbers, theorem or lemma labels and pages are in SOURCES.csv. We screened the exact 1402 Lean modules and CATALOG.csv in Batch24_1402Modules_Verified.zip (SHA-256 a10592729da0428c10cc58c841dfe6b81b4bf89da14c3dc3d6ffa9906b219831). Searches by source title, significant mathematical terms and distinctive names did not find exact earlier modules. Three related results were examined explicitly: Batch24 WeightedFibonacciLucasAddition (Perminova et al., symmetric weights and Binet addition identity, unlike this batch's asymmetric geometric sums); SquareTriangularExchange (Kim/Park square-triangular additivity, unlike T2/T2 finite classification); ArithmeticGCDRemainder (Prunescu/Shunia's B≡1 case, unlike the full signed two-case statement in the separate JIS article). The general remainder extraction result includes a known special case; it is not presented as a new special case.

The pinned Mathlib tree c44e0c8ee63ca166450922a373c7409c5d26b00b was searched for the distinctive target terms. Standard reusable algebraic, finite sum, binomial and permutation facts are imported; none of the exact target formalizations were found in that bounded text search.

## Explicit public declarations, not completed proofs on inspected revision

Direct GitHub source read at [Deicyde/atlas-lean bbef716f89863df0205ca6a4cbb8512e5c894d09](https://github.com/Deicyde/atlas-lean/commit/bbef716f89863df0205ca6a4cbb8512e5c894d09), the mirror commit whose message says upstream main was taken as wiki. Below we confirmed exact source declaration with theorem_wanted, not a completed proof. These are public **statements** and are credited. No first-statement claim. Indexed ATLAS and Trough pages were cross-checked; Trough reports snapshot 035e1808 for its sections. Direct reads of the same paths in facebookresearch/atlas-lean main did not succeed through available connector; we do not assert current upstream coverage. GitHub code-search by exact names returned empty even for the inspected declarations, so search index absence is not strong evidence.

| Target | Prior declaration |
|---|---|
| Bradshaw Proposition 2 | odd_of_arithmeticDerivative_collatz_comm |
| Bradshaw Propositions 8, 10 | IsCompatibleSemiprimePair.mod_three, .mod_four |
| Schwab Corollary 4 | disc_mul_fibAB |
| Schwab Theorem 5(a) | sum_neg_b_pow_lucasAB |
| Schwab Theorem 10(a) | sum_neg_b_pow_fibAB_disc |
| Schwab Theorem 12 | sum_c_pow_fibAB |
| Schwab Corollary 11 | sum_neg_b_pow_fibAB_even_prod |
| Coons Lemma 5 | eq_iff_relativePosition_eq |
| Coons Lemma 39 | golden_eigenvector_iff |
| Orozco Theorem 5 | sum_cubes_eq_lucasTriangular_sq |
| Park Lemma 2 | multiplicative_additive_on_sum_two_triangular_eq_id_le_21 |
| Prunescu/Shunia Lemma 7(i),(ii) | emod_emod_eq_abs_mul_ediv_emod_of_neg, neg_emod_emod_eq_mul_one_add_ediv_emod_of_pos |
| Ta Proposition 22 | cyclicHolomorph_isConj_iff |

Exact inspected files, with Git blob IDs:
- [ABFibonacciIdentitiesWanted.lean](https://github.com/Deicyde/atlas-lean/blob/bbef716f89863df0205ca6a4cbb8512e5c894d09/WantedExt/NumberTheory/Recurrences/ABFibonacciIdentitiesWanted.lean), blob 4a129438c39da174efdbebadf4df23bb18c5d0d9.
- [CollatzArithmeticDerivativeWanted.lean](https://github.com/Deicyde/atlas-lean/blob/bbef716f89863df0205ca6a4cbb8512e5c894d09/WantedExt/NumberTheory/CollatzArithmeticDerivativeWanted.lean), blob 2b234db505ecc4e969717164849895e7cf4196f5.
- [RelativePositionBinaryWordsWanted.lean](https://github.com/Deicyde/atlas-lean/blob/bbef716f89863df0205ca6a4cbb8512e5c894d09/WantedExt/Combinatorics/RelativePositionBinaryWordsWanted.lean), blob 93e1efe846d9bda0087b6fb71a975a9bc7fe701d.
- [LucasPolytopicNumberWanted.lean](https://github.com/Deicyde/atlas-lean/blob/bbef716f89863df0205ca6a4cbb8512e5c894d09/WantedExt/NumberTheory/LucasPolytopicNumberWanted.lean), blob c96b2dbfb1f1f349e535cc3d5b73f95ee6f3d453.
- [MultiplicativeTriangularAdditiveWanted.lean](https://github.com/Deicyde/atlas-lean/blob/bbef716f89863df0205ca6a4cbb8512e5c894d09/WantedExt/NumberTheory/ArithmeticFunction/MultiplicativeTriangularAdditiveWanted.lean), blob 22ae3dd7ab3b4946374c004ec67548b65c448ebc.
- [CRecursiveModularRepresentationsWanted.lean](https://github.com/Deicyde/atlas-lean/blob/bbef716f89863df0205ca6a4cbb8512e5c894d09/WantedExt/NumberTheory/CRecursiveModularRepresentationsWanted.lean), blob db0990f91affe94ec30b53273857620b53d40520.
- [VirtualQuandleWanted.lean](https://github.com/Deicyde/atlas-lean/blob/bbef716f89863df0205ca6a4cbb8512e5c894d09/WantedExt/Algebra/VirtualQuandleWanted.lean), blob 9d040a4e63ff6fd19a3d15701d0a120bee68e7c3.

Indexed queries over exact paper names, author + lemma names, keywords "Lean", "formalization", "theorem_wanted", site-restricted ATLAS and Trough queries found no exact completed public Lean proof for Shakov Lemma 5, Pawelski/Szepietowski Lemmas 3–4 or Lemma 17, Greene/Higgins Corollary 9, Cori/Hetyei Lemma 2, and Cereceda Lemmas 4 or 7. This is not an exhaustive claim: other code repositories, alternate formulations, unindexed pages and newer revisions may exist. We did not import/copy their proof code; the project independently proves the source statements. No global-first claim.

# Hamilton Olympiad 2025 Q4: incorrect optional prime-factorization statement

[Official solution PDF p.5](https://ukmt.org.uk/wp-content/uploads/2025/03/Hamilton_2025_Solutions.pdf#page=5), visually inspected on 2026-12-27. The parenthetical following the correct PIN derivation labels 9085 = 5 × 1817 as a prime factorization and refers to proving 1817 prime. This is false: 1817 = 23 × 79, so the actual prime factorization is 5 × 23 × 79. All three factors are prime.

The primary reasoning and final PIN result 1817 are unaffected: the multiplier-plus-one is between 2 and 9, and the only divisor of 9085 in this range is 5. The independent Lean file proves the factorization, primality of the three components, compositeness of 1817, and small-divisor claim.

This is a proposed correction of a local false mathematical statement in the published solution, not an author-issued erratum. It is not counted as an additional contest problem.

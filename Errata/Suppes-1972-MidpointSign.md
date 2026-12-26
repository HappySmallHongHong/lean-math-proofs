# Suppes: local sign typo, not invalid representation theorem

Patrick Suppes, *Finite Equal-Interval Measurement Structures* (1972), printed p.60 / PDF p.17, the proof of Theorem 3, [visually inspected scan](https://suppescorpus.stanford.edu/sites/g/files/sbiybj32751/files/media/file/finite_equal-interval_measurement_structures_118.pdf#page=17). Theorem 3 states a midpoint sum relation; one intermediate proof line uses subtraction instead of addition, and the subsequent recurrence is consistent with the sum. Example (3,2,1) invalidates the intermediate minus relation: (2 × 2 ≠ 3−1), while (2 × 2 = 3+1). The corrected recurrence follows immediately from (2b=a+c), not from (2b=a-c). The theorem itself is not refuted.

Separate non-counted companion [SuppesMidpointSign.lean](SuppesMidpointSign.lean) establishes `printedFailure`, `correctRecurrence`, `printedRecurrence`. This is not an additional main formalization count.

This is an independent observation; no matching official correction surfaced in bounded public searches. No author or publisher agreement is implied.

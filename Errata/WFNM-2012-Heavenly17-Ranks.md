# Heavenly 17, published solution error (not a new main proposition)

Andy Liu, *Heaven and Earth*, Mathematics Competitions 25(2) (2012), p.30, [official PDF p.34](https://www.wfnmc.org/Journal%202012%202.pdf#page=34).

The published existence example assigns hours and dollars in the same ascending order, but the two statements must have equal truth values for each inhabitant. For the most-hours and most-income inhabitant the first claim is true and the second false. The stated construction therefore fails. Moreover, the argument excluding at least 111 people uses the largest hours among those whose second claim is true, where the appropriate choice is the smallest; the argument excluding 101–109 uses the least income among the ten whose first claim is true, where the appropriate choice is the greatest. These are proof slips, not a false final answer.

The corrected witness reverses the income ranks relative to hours ranks: with 110 distinct ranks, a work rank r means exactly r people work more, and income rank 109−r means exactly 109−r people earn more. Then r<10 holds exactly when 109−r≥100. The companion file proves the same-order example impossible for any rank permutation and verifies the corrected example. The main file proves uniqueness by counting the two equinumerous rank subsets.


[Standalone Lean companion](HeavenEarth2012Heavenly17Erratum.lean), actual strict compiler EXIT=0. Not counted as a main module.

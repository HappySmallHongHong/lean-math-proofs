# Independent local correction: Andy Liu (2012)

**Heavenly 6, solution printed p25 / PDF p29**, [page](https://www.wfnmc.org/Journal%202012%202.pdf#page=29). Wrap mapping uses 1001 twice, first mapped to1 and then erroneously to2 with 2002. Correct second label 1002 maps to2. The claim of no repetition needs the stride-period fact; mere congruence 1 mod5 alone does not imply injectivity. Companion `HeavenEarth2012CircleWrap.lean` verifies corrected one-based wrap, exact period (15k mod1000=0 ↔ k mod200=0), and injectivity on k<200. Repetitions at k=0 and 200 illustrate insufficiency of residue-class information outside that range. Main result 800 unmarked remains correct.

[Lean companion](HeavenEarth2012CircleWrap.lean). Independently verified, not an official corrigendum nor a new counted main module.

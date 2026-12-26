# Local cube-face count and label typo: Andy Liu (2012)

Primary source: Andy Liu, *Heaven and Earth*, Mathematics Competitions 25(2) (2012), Earthly Problem 3, solution pp.17–18, [printed p.18 / PDF p.22](https://www.wfnmc.org/Journal%202012%202.pdf#page=22). Independent review visually confirms the two local errors; bounded title/issue/passage search found no separate official corrigendum (2026-12-26).

The solution's top line calls the remaining faces coloured and evaluates 162−54 as 158 while equating it to 2×54. The intended count is **uncoloured** faces, 162−54=108=2×54. There are 27 cubes, six unit faces per cube, and 54 original exterior faces on the six 3×3 planes. Under uniform paint rate, unpainted area is twice the original 54 faces, hence 12 grams rather than any value based on 158. The source's final 12g is correct.

[Lean companion](HeavenEarth2012Earthly3Faces.lean) models finite unit-cube faces, proves the counts and exact contradiction/correction, and the conditional paint calculation. [Strict verification](VERIFICATION.txt). This is not a refutation of the final answer; no author contact, no formal external confirmation and no main-module count.

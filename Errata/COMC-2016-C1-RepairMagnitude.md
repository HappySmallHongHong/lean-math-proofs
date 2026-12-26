# Local wording clarification: COMC 2016 C1

Primary source: Canadian Mathematical Society, [official 2016 COMC solutions, C1(b)–(c), PDF pp.7–8](https://cms.math.ca/wp-content/uploads/2024/06/comc2016-official-solutions-en.pdf#page=7). The question text describes d2 as positive while part (c) applies to all three-term sequences. For a three-term sequence already arithmetic, the necessary change of the last term is zero; for example the sequence (1,2,3) has d1=d2=0. The consistent definition allows nonnegative magnitudes.

The midpoint repair changes b by |(a+c)/2−b| and the endpoint repair changes c by |2b−a−c|. The correct relation d2=2d1 holds even at zero; the official numerical answer and proof are unchanged.

[Main checked module](../LeanMathProofs/Batch16/COMC2016C1.lean) proves repairs, the general relation and the exact already-arithmetic zero witness. [Batch verification](../Batch16/VERIFICATION.txt). Independent local wording clarification, not a newly counted proof or external author-approved corrigendum. Bounded search located no separate correction, no contact made.

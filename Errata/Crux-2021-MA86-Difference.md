# Local recurrence sign typo: Crux MA86 (2021 solution)

Primary source: Crux Mathematicorum 47(3) (March 2021), solution MA86, Sigma Problem Solving Group, [printed p.124 / PDF p.7](https://cms.math.ca/wp-content/uploads/2021/04/CRUXv47n3-b.pdf#page=7). Independently visually inspected. Bounded erratum search found no separate official correction as of 2026-12-26.

The definition of z_n is printed with addition x_(n+4)+y_(n+4), yet the next line subtracts recurrences and lists z_0=0, z_1=−1. The source gives x_4=y_4=4 and x_5=6,y_5=7: the printed sums are 8 and 13, not 0 and −1. Correct the definition to x_(n+4)−y_(n+4). Conditional on the two published recurrences, the difference satisfies z_(n+2)=z_(n+1)−z_n, hence six-periodicity and z_2010=z_0=0, supporting the original x_2014=y_2014 conclusion.

[Lean companion](CruxMA86DifferenceTypo.lean) verifies the contradiction, difference recurrence, six-periodicity, and stated equality under the source recurrence assumptions. It does not prove the underlying board-path counting recurrence or claim a new solution of the full original problem. The source final conclusion is unchanged. [Strict verification](VERIFICATION.txt). Not counted as main module. No author contact or official endorsement.

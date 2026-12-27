# Separate, non-counted correction: Coons, Ramsey, Strungaru, JIS 28 (2025) Art. 25.1.5, Lemma 25, p.13
Primary PDF: https://cs.uwaterloo.ca/journals/JIS/VOL28/Coons/coons6.pdf#page=13

The printed consequence is (1−c)n+1 ≤ r(n) ≤ cn. The very next proof paragraph instead correctly derives c(1−n)+1 ≤ r(n) ≤ cn from p_a(n)≤(c+1)(n−1), p_a(n)≥n−1, p_b(n)≤(c+1)n−1, p_b(n)≥n. The lower bound in the display is a local typo, not a flaw in the rest of the paper or a new result claimed by us.

For the periodic word (abb)^ω, the n=4 positions are p_a(4)=9 and p_b(4)=5, so r(4)=−4. Maximum gap between a occurrences is 3, both b gaps ≤3, p_b(1)=1, hence the longest run c is 2 by the paper’s equation (1). The printed inequality demands −4≥−3, false. The corrected lower bound is −5 and holds. The counterexample and corrected bound are independently verified in Lean, including occurrence enumerations and maximum-gap check; zero-based occurrence index m corresponds to paper n=m+1.

Prior disclosure: the ATLAS page [Relative Position in Binary Words](https://deicyde.github.io/atlas-lean/roadmap/Combinatorics/combinatorics-on-words/morphic-sturmian-words/relative-position-in-binary-words/index.html) already identifies the same erroneous display and corrected lower bound (its label omits the published Lemma 25 numbering). In the directly fetched revision bbef716f89863df0205ca6a4cbb8512e5c894d09, RelativePositionBinaryWordsWanted.lean blob 93e1efe846d9bda0087b6fb71a975a9bc7fe701d contains theorem_wanted letterPosition_le_of_run_le and its companion, not a completed proof. This is a known error notice, independently formalized as a companion, not counted among the twenty results or claimed as original discovery.


Exact verified Lean companion: [CoonsLemma25Correction.lean](CoonsLemma25Correction.lean). Root independent verification: [log](../Batch25/root-strict-logs/CoonsLemma25Correction.log); no claim of newly discovering this known typo.

# Batch 25 contest: 20 historical UKMT Junior Mathematical Olympiad questions

Official UKMT past papers; 2019, 2021–2026. Each entry is our own mathematical paraphrase and independent Lean code. Questions and official solutions retain UKMT copyright; no scans, copyrighted text or third-party Lean proof code are redistributed. Links point to original question and solution page. Public-source PDFs were inspected through web access; no claim of locally pinned PDF bytes. Lean file SHA-256s separately recorded. A bounded screening record is included; a negative result does not prove worldwide novelty. This is a student learning experiment, not a peer-reviewed research claim.

The arithmetic and combinatorics target statements are exact within explicit models; geometry-to-arithmetic bridges are described in prose, not claimed to be Lean synthetic geometry proofs. Kernel finite counting using decide is disclosed. The only audited axioms are the standard Lean/Mathlib axioms propext, Classical.choice, Quot.sound (or none). No native_decide, sorry/admit or custom axioms.

## UKMTJMO2019B1
- Source: [official question](https://ukmt.org.uk/wp-content/uploads/2023/08/jmo-2019-q.pdf#page=3); [official solution](https://ukmt.org.uk/wp-content/uploads/2023/08/jmo-2019-s.pdf#page=5).
- Model: Four distinct decimal digits J,M,O,I, with J,I nonzero, and JMO added three times equals IMO.
- Result: Exact digit quadruples (1,5,0,4) and (2,5,0,7).
- Proof: Reduce the displayed sum to a linear decimal equation and use bounded digit cases.
- Checks: Both witnesses and excluded zero-leading/non-distinct possibilities are encoded by full iff.
- Scope: Mathematical model as stated; ordinary geometry interpretation where applicable. All bounds/witnesses checked.
- Public prior screen: No exact fingerprint candidates under bounded searches.

## UKMTJMO2019B2
- Source: [official question](https://ukmt.org.uk/wp-content/uploads/2023/08/jmo-2019-q.pdf#page=3); [official solution](https://ukmt.org.uk/wp-content/uploads/2023/08/jmo-2019-s.pdf#page=5).
- Model: Positive integer K such that 8000K is a perfect square.
- Result: Minimum K=5, with square 200².
- Proof: Smaller K would force a root below 200. Exclude the four small K by bounding each possible square root between consecutive integers; witness K=5.
- Checks: Explicit upper witness and every K in 1..4 excluded.
- Scope: Mathematical model as stated; ordinary geometry interpretation where applicable. All bounds/witnesses checked.
- Public prior screen: Workbook #77355 sequence sum 8000 and #82132 unrelated polynomial coefficient, not same proposition.

## UKMTJMO2019B5
- Source: [official question](https://ukmt.org.uk/wp-content/uploads/2023/08/jmo-2019-q.pdf#page=3); [official solution](https://ukmt.org.uk/wp-content/uploads/2023/08/jmo-2019-s.pdf#page=8).
- Model: Digital 24-hour display HH:MM; hours 0..23 and minutes 0..59, leading zeroes allowed.
- Result: Exactly 450 displayed times contain digit 5.
- Proof: Filter all 24×60 hour/minute pairs using the four decimal positions; kernel checks the count.
- Checks: Positive cases 05:00 and 23:55, negative 04:44; exact finite domain.
- Scope: Mathematical model as stated; ordinary geometry interpretation where applicable. All bounds/witnesses checked.
- Public prior screen: No exact fingerprint candidates under bounded searches.

## UKMTJMO2021B1
- Source: [official question](https://ukmt.org.uk/wp-content/uploads/2023/08/JMO_2021-question-paper-1.pdf#page=3); [official solution](https://ukmt.org.uk/wp-content/uploads/2023/08/JMO_2021_solutions-1.pdf#page=6).
- Model: 2×2 crossnumber: across top is a two-digit prime, other three across/down readings are two-digit perfect squares. No reading has leading zero.
- Result: Unique grid 83 over 16 (down 81 and 36).
- Proof: Finite square range 16,25,36,49,64,81. Enumerate three square conditions and retain the one top prime.
- Checks: Exact iff and explicit valid grid; 81 over16 fails prime.
- Scope: Exact classification of digit grid, prime and equivalent square enumeration proved for two-digit values.
- Public prior screen: No exact fingerprint candidates under bounded searches.

## UKMTJMO2021B4
- Source: [official question](https://ukmt.org.uk/wp-content/uploads/2023/08/JMO_2021-question-paper-1.pdf#page=3); [official solution](https://ukmt.org.uk/wp-content/uploads/2023/08/JMO_2021_solutions-1.pdf#page=7).
- Model: Different nonzero digits A,B,C satisfy ABC+BCA+CAB=ABBC.
- Result: Unique digits (1,9,8), corresponding to 198+981+819=1998.
- Proof: The three cyclic numeral sum equals 111(A+B+C); the target has place-value coefficients 1000,110,1. Bounded linear Diophantine solve.
- Checks: Valid triple and invalid equal-digit example independently checked.
- Scope: Mathematical model as stated; ordinary geometry interpretation where applicable. All bounds/witnesses checked.
- Public prior screen: No exact fingerprint candidates under bounded searches.

## UKMTJMO2021B5
- Source: [official question](https://ukmt.org.uk/wp-content/uploads/2023/08/JMO_2021-question-paper-1.pdf#page=3); [official solution](https://ukmt.org.uk/wp-content/uploads/2023/08/JMO_2021_solutions-1.pdf#page=8).
- Model: Positive integer Fibonacci-type sequence with first two terms a,b; eighth term 400.
- Result: Exactly (a,b)=(11,24),(24,16),(37,8); smallest third term 35.
- Proof: Expand recurrence to eighth term 8a+13b; derive and enumerate the three admissible positive solutions.
- Checks: Independent recurrence expansion and attaining example, plus exclusion of third term 34.
- Scope: Mathematical model as stated; ordinary geometry interpretation where applicable. All bounds/witnesses checked.
- Public prior screen: No exact fingerprint candidates under bounded searches.

## UKMTJMO2022B2
- Source: [official question](https://ukmt.org.uk/wp-content/uploads/2023/08/JMO_2022_Paper-1.pdf#page=3); [official solution](https://ukmt.org.uk/wp-content/uploads/2023/08/JMO_2022_Solutions.pdf#page=6).
- Model: Two-digit interior angles ab,ac,cd,bd read from a 2×2 digit grid, sum 360 degrees; a,b,c nonzero digit, d digit.
- Result: Four digit-grid patterns; three unordered angle multisets {89,89,91,91}, {72,92,97,99}, {82,82,98,98}.
- Proof: All source digit conditions and angle sum yield one bounded linear equation. Solve exactly; repeated angle multiset from b,c interchange is retained in ordered digit classification.
- Checks: Four grids attain the angle sum; a=7 excluded. Geometry scope uses ordinary quadrilateral interior angles sum, all positive <180.
- Scope: 2×2 digit readings from source diagram; uses standard quadrilateral angle sum 360°. Positive angles all below 100°; classifications are digit-arrangements, hence specify all angle sets. Geometry realization not constructed synthetically.
- Public prior screen: No exact fingerprint candidates under bounded searches.

## UKMTJMO2023B5
- Source: [official question](https://ukmt.org.uk/wp-content/uploads/2023/08/Junior-Mathematical-Olympiad-2023-Paper-2.pdf#page=3); [official solution](https://ukmt.org.uk/wp-content/uploads/2023/08/Junior-Mathematical-Olympiad-2023-Solutions.pdf#page=7).
- Model: Decimal eleven-digit number A123456789B with A 1..9, B 0..9. Exactly eight divisibility tests by integers 1..9 succeed.
- Result: Unique outer digit pair A=3,B=6, number 31234567896.
- Proof: Compute divisibility count at the 90 original possibilities, kernel checking exact arithmetic and uniqueness.
- Checks: Exact iff; concrete valid numeral and nearby non-example.
- Scope: Mathematical model as stated; ordinary geometry interpretation where applicable. All bounds/witnesses checked.
- Public prior screen: No exact fingerprint candidates under bounded searches.

## UKMTJMO2023B6
- Source: [official question](https://ukmt.org.uk/wp-content/uploads/2023/08/Junior-Mathematical-Olympiad-2023-Paper-2.pdf#page=3); [official solution](https://ukmt.org.uk/wp-content/uploads/2023/08/Junior-Mathematical-Olympiad-2023-Solutions.pdf#page=8).
- Model: Five circles in the official diagram: four vertices of a square with cyclic edges and one extra vertex joined only to lower-right corner; three labeled colors.
- Result: Exactly 36 proper colorings.
- Proof: Enumerate all 3^5 assignments filtered by five edges. This includes all color permutations as distinct.
- Checks: Valid witness with distinct neighboring colors, invalid constant coloring; exact count.
- Scope: Mathematical model as stated; ordinary geometry interpretation where applicable. All bounds/witnesses checked.
- Public prior screen: No exact fingerprint candidates under bounded searches.

## UKMTJMO2024B3
- Source: [official question](https://ukmt.org.uk/wp-content/uploads/2024/06/JMO-2024-Questions.pdf#page=3); [official solution](https://ukmt.org.uk/wp-content/uploads/2024/06/JMO-2024-Solutions.pdf#page=7).
- Model: Arrange integers 1..n around circle, adjacent numbers have opposite parity and never differ by 1. Represent cyclic ordering by a bijective labeling on Fin n (label = value+1).
- Result: Smallest possible n=8.
- Proof: For n=2 adjacency invalid. If n≥3, the two distinct neighbors of label3 must be even, but never 2 or 4; they must be at least6 and8. Construct explicit cyclic eight-label witness.
- Checks: Exact physical cyclic adjacency and distinctness, witness n8, impossibility for every 2≤n<8.
- Scope: Cyclic ordering on Fin n requires n≥2; source excludes degenerate one-position circle. Actual bijective ordering; no graph-isomorphism assumption.
- Public prior screen: No exact fingerprint candidates under bounded searches.

## UKMTJMO2024B4
- Source: [official question](https://ukmt.org.uk/wp-content/uploads/2024/06/JMO-2024-Questions.pdf#page=3); [official solution](https://ukmt.org.uk/wp-content/uploads/2024/06/JMO-2024-Solutions.pdf#page=7).
- Model: Piggy bank with x pound coins and y pennies, at least one coin; swapping counts halves the total value.
- Result: All solutions x=199k,y=98k for integer k≥1; least amount 19998 pence.
- Proof: The exchange equation is 98x=199y. The Bézout identity 33·199−67·98=1 gives divisibility; classify positive solution and minimum.
- Checks: Exact minimum witness, zero case rejected by nonempty assumption.
- Scope: Mathematical model as stated; ordinary geometry interpretation where applicable. All bounds/witnesses checked.
- Public prior screen: Workbook record identifiers #19998/#77319; IMO1998P2 unrelated combinatorics; prior Mao elliptic estimate and WDistance metric background. No same exchange equation.

## UKMTJMO2024B6
- Source: [official question](https://ukmt.org.uk/wp-content/uploads/2024/06/JMO-2024-Questions.pdf#page=3); [official solution](https://ukmt.org.uk/wp-content/uploads/2024/06/JMO-2024-Solutions.pdf#page=9).
- Model: Pair each integer from 1 through 2n into n pairs, every pair sum divisible by 3. A fixed-point-free involution on Fin (2n) encodes pairing with label i+1.
- Result: Pairing exists iff n mod 3=0 or 1.
- Proof: Necessity: sum of all labels divisible by3, since symmetric pair sums imply twice the total divisible by3. Sufficiency for n≡1, pair opposite ends; for n≡0, pair within six blocks as (1,2),(3,6),(4,5).
- Checks: Full involution construction on each residue class, explicit nonexistence n≡2; no count-only relaxation.
- Scope: Exact fixed-point-free involution, standard pair partition correspondence. Includes n=0 trivial empty extension.
- Public prior screen: USA1977P1 algebra; IMO2005P6 paircounts for six-element subset system; prior CruxMA154 counts 81 outcomes and modulo4 remaining sums, not pair partition.

## UKMTJMO2025Q1
- Source: [official question](https://ukmt.org.uk/wp-content/uploads/2025/06/JMO-2025-Paper.pdf#page=2); [official solution](https://ukmt.org.uk/wp-content/uploads/2025/06/JMO-2025-Solutions.pdf#page=2).
- Model: Large outer square side a+b, two white squares sides a>b>0 integer. Shaded complementary rectangles have total area 286.
- Result: (a,b)=(143,1) or (13,11).
- Proof: Two shaded rectangles each area ab; ab=143. Since b<a, b²<143 implies b≤11. Enumerate divisors in this bounded range.
- Checks: Both exact solutions satisfy original area equation; negative (14,11).
- Scope: Geometry-to-area bridge: two complementary rectangles each a×b. Lean solves the full exact resulting integer equation; synthetic geometry not formalized.
- Public prior screen: Prior Grüss bound article page numbers 127–143 incidental.

## UKMTJMO2025Q2
- Source: [official question](https://ukmt.org.uk/wp-content/uploads/2025/06/JMO-2025-Paper.pdf#page=2); [official solution](https://ukmt.org.uk/wp-content/uploads/2025/06/JMO-2025-Solutions.pdf#page=2).
- Model: Four nonzero decimal digits a,b,c,d. a=2c and d=3b; the numeral is divisible by9.
- Result: Unique code 4329, digits 4,3,2,9.
- Proof: Bounds c≤4,b≤3; convert numeral modulo9 to digit sum and solve exactly.
- Checks: Full iff, valid numeral and excluded nearby choice; fictitious contest PIN, no actual account.
- Scope: Mathematical model as stated; ordinary geometry interpretation where applicable. All bounds/witnesses checked.
- Public prior screen: No exact fingerprint candidates under bounded searches.

## UKMTJMO2025Q4
- Source: [official question](https://ukmt.org.uk/wp-content/uploads/2025/06/JMO-2025-Paper.pdf#page=2); [official solution](https://ukmt.org.uk/wp-content/uploads/2025/06/JMO-2025-Solutions.pdf#page=3).
- Model: Five positive integers a,a+6,a+12,a+18,a+24 all prime.
- Result: Exactly a=5.
- Proof: Among five consecutive residue classes modulo5 one is divisible by5. Primality forces that term to be5, hence a=5.
- Checks: All five primes at a=5 certified; arbitrary unbounded natural domain.
- Scope: Mathematical model as stated; ordinary geometry interpretation where applicable. All bounds/witnesses checked.
- Public prior screen: No exact fingerprint candidates under bounded searches.

## UKMTJMO2025Q6
- Source: [official question](https://ukmt.org.uk/wp-content/uploads/2025/06/JMO-2025-Paper.pdf#page=3); [official solution](https://ukmt.org.uk/wp-content/uploads/2025/06/JMO-2025-Solutions.pdf#page=5).
- Model: Sum of positive divisors of n, with n>2025; find the first odd divisor sum.
- Result: Minimum n=2048, whose positive divisors sum to4095.
- Proof: Verify finite candidate window 2026..2047 using exact divisor sums, and show 2048 has odd divisor sum. The lower bound uses all n>2025 not arbitrary cutoff.
- Checks: Explicit exact sums at endpoints and negative previous integer; no computation beyond Lean kernel.
- Scope: Mathematical model as stated; ordinary geometry interpretation where applicable. All bounds/witnesses checked.
- Public prior screen: No exact fingerprint candidates under bounded searches.

## UKMTJMO2026Q1
- Source: [official question](https://ukmt.org.uk/wp-content/uploads/2026/06/JMO_Paper_2026-2.pdf#page=2); [official solution](https://ukmt.org.uk/wp-content/uploads/2026/06/JMO_Solutions_2026-2.pdf#page=2).
- Model: Displayed word-sum YUMS+YUM=2026, all four letters decimal digits (source does not require distinctness).
- Result: Unique digits (1,8,4,2).
- Proof: Use exact place-value equality 1100Y+110U+11M+S=2026 and digit bounds.
- Checks: Full iff, valid 1842+184=2026, excluded if Y=0.
- Scope: Mathematical model as stated; ordinary geometry interpretation where applicable. All bounds/witnesses checked.
- Public prior screen: Mathlib numerical pi bound incidental 1842/184/2026 digit substrings.

## UKMTJMO2026Q3
- Source: [official question](https://ukmt.org.uk/wp-content/uploads/2026/06/JMO_Paper_2026-2.pdf#page=2); [official solution](https://ukmt.org.uk/wp-content/uploads/2026/06/JMO_Solutions_2026-2.pdf#page=3).
- Model: Two piles x,y of coins; first transfer3 from y to x then half of x to y; reverse roles next night; exact integral half transfers and final original counts.
- Result: All admissible integer solutions satisfy x=2y−3; total divisible by3. In fact any y≥3 realizes such return.
- Proof: Encode both intermediate half-transfer quantities as integers and final state; second half-transfer relation directly gives x+3=2y. Show converse construction with positive counts and legal transfers.
- Checks: Concrete (3,3) and non-returning (4,3); full return characterization.
- Scope: Mathematical model as stated; ordinary geometry interpretation where applicable. All bounds/witnesses checked.
- Public prior screen: No exact fingerprint candidates under bounded searches.

## UKMTJMO2026Q4
- Source: [official question](https://ukmt.org.uk/wp-content/uploads/2026/06/JMO_Paper_2026-2.pdf#page=2); [official solution](https://ukmt.org.uk/wp-content/uploads/2026/06/JMO_Solutions_2026-2.pdf#page=4).
- Model: A cube vertex is encoded by three binary coordinates; select three distinct vertices, not all on a common face. Since labels are bijective, count independent of chosen labeling.
- Result: 32 unordered triples not all on a common face.
- Proof: Enumerate all 3-element subsets of the 8 binary vertices; a face is exactly a fixed value of one coordinate. Kernel checks count.
- Checks: Explicit triple not lying on a common cube face valid, one-face triple invalid.
- Scope: Binary-coordinate cube, unordered triples, face iff one coordinate fixed; no synthetic Euclidean face construction.
- Public prior screen: No exact fingerprint candidates under bounded searches.

## UKMTJMO2026Q6
- Source: [official question](https://ukmt.org.uk/wp-content/uploads/2026/06/JMO_Paper_2026-2.pdf#page=3); [official solution](https://ukmt.org.uk/wp-content/uploads/2026/06/JMO_Solutions_2026-2.pdf#page=6).
- Model: 3×3 grid orthogonal walks beginning in center, 2n steps and back to center; all distinct walks counted, revisits allowed.
- Result: One empty walk, and exactly 4·8^(n−1) for positive n.
- Proof: Recursively count actual walks ending at each labeled cell. At even times only center and corners occur. Two-step center count is 4 center+8 per-corner count; each corner count becomes 2 center+4 per-corner count. Thus center count doubles per-corner count and grows eightfold after the first pair.
- Checks: Actual finite adjacency and recurrence; independent direct 0,2,4 step counts 1,4,32.
- Scope: Finite cell adjacency; actual path counting recurrence by last step, independent finite base cases. No geometric embedding needed.
- Public prior screen: No exact fingerprint candidates under bounded searches.


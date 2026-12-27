# B24 Contest: 20 source-specific Lean formalizations

Official UKMT ended historical paper PDFs, all question-page references are PDF p.3; corresponding organizer solution pages below, checked 2026-12-27. Problem formulations are independent mathematical paraphrases; no full copyrighted paper or solution reproduced. Geometry formalizations use stated metric, normalized coordinate, similarity or area identities rather than complete Euclidean constructions; precise modeled conclusion is recorded. Digit sums, integer enumeration and finite counts use kernel-resolved computation; no native or external oracle. Source PDF URLs are verified from organizer links or PDF web rendering; source PDF file digest not asserted.

## Cayley2024Q2
- Official question: [paper](https://ukmt.org.uk/wp-content/uploads/2024/03/Cayley-Mathematical-Olympiad-2024-Question-Paper-1-1.pdf#page=3); [official solution](https://ukmt.org.uk/wp-content/uploads/2024/03/Cayley-Solutions-2024.pdf#page=3).
- Model: Scoring: first 15 correct worth 5, next 5 and last 5 correct worth 6 each, wrong next −1 and wrong last −2. Total 80. Let a,b,d count correct in each group and c,e wrong in latter groups.
- Formal target: Exactly 14,15,16,17 correct are possible.
- Independent proof idea: The score equation and group capacities bound the number correct. For each of the four possible totals exhibit legal counts.
- File: `LeanMathProofs/Batch24/Cayley2024Q2.lean` SHA256 `2fd5e9d388d914d6d25df0d129b79818c17254ab1ae7ec8f3ab0a9156648d9f4`. Audited: classify.

## Cayley2024Q3
- Official question: [paper](https://ukmt.org.uk/wp-content/uploads/2024/03/Cayley-Mathematical-Olympiad-2024-Question-Paper-1-1.pdf#page=3); [official solution](https://ukmt.org.uk/wp-content/uploads/2024/03/Cayley-Solutions-2024.pdf#page=4).
- Model: Positive integer n<2024 divisible by 39 times its decimal digit sum.
- Formal target: Exact four integers 351,702,1053,1404.
- Independent proof idea: Since 39 divides n, write n=39k with 1≤k≤51. Four-place decimal digit sum is exact in n<2024; kernel enumeration of 51 positive k finds four values.
- File: `LeanMathProofs/Batch24/Cayley2024Q3.lean` SHA256 `3352c0d9edb0a627ca44674827b19af48eacaec0aedc634c51ccf27b312c993b`. Audited: finite_classification, classify.

## Cayley2025Q1
- Official question: [paper](https://ukmt.org.uk/wp-content/uploads/2025/03/Cayley_2025_Paper.pdf#page=3); [official solution](https://ukmt.org.uk/wp-content/uploads/2025/03/Cayley_2025_Solutions.pdf#page=2).
- Model: Nonzero leading digit a and digit b of a two-digit integer satisfying 10a+b=a+b².
- Formal target: Unique integer 89, with a=8,b=9.
- Independent proof idea: The identity 9a=b(b−1) and bounded digits permit complete enumeration.
- File: `LeanMathProofs/Batch24/Cayley2025Q1.lean` SHA256 `85acd7c1dd00dc8e92eee6eceb4c8524a3ecf4cf6efb4fbc21b1d9fbbcfd265b`. Audited: classify.

## Cayley2025Q3
- Official question: [paper](https://ukmt.org.uk/wp-content/uploads/2025/03/Cayley_2025_Paper.pdf#page=3); [official solution](https://ukmt.org.uk/wp-content/uploads/2025/03/Cayley_2025_Solutions.pdf#page=4).
- Model: Rectangular block sides 7,8,x with x>8. Cylindrical tank base area a; same water volume v at heights 7,6,5 after rotating block. Water remains below or equal block top in each configuration.
- Formal target: x=10,a=140,v=420; removing block lowers water from 5 to 3, drop 2.
- Independent proof idea: Cross-sectional water area is tank minus block footprint. Subtract three volume equalities to solve x and a, then divide v by a.
- File: `LeanMathProofs/Batch24/Cayley2025Q3.lean` SHA256 `3902c81886f933e6581fa2dc45a48bb460f7480d0a8d4f0658250ef0d8bc06b6`. Audited: classify.

## Cayley2025Q5
- Official question: [paper](https://ukmt.org.uk/wp-content/uploads/2025/03/Cayley_2025_Paper.pdf#page=3); [official solution](https://ukmt.org.uk/wp-content/uploads/2025/03/Cayley_2025_Solutions.pdf#page=6).
- Model: Three-digit PIN uses only digits 1..9. Rotated nine-key pad maps every digit d to 10−d. New integer is positive integral multiple k of original.
- Formal target: Exactly PIN values 111,185,222,555.
- Independent proof idea: Rotated integer is 1110−x. Hence (k+1)x=1110, with 2≤k+1≤10; inspect these factors and reject zero digits.
- File: `LeanMathProofs/Batch24/Cayley2025Q5.lean` SHA256 `997b4bd4b7d6f0223246177b899e45ca13c38720844a6cb6b84117059819b560`. Audited: classify.

## Cayley2026Q1
- Official question: [paper](https://ukmt.org.uk/wp-content/uploads/2026/03/Cayley_Paper_2026.pdf#page=3); [official solution](https://ukmt.org.uk/wp-content/uploads/2026/03/Cayley_Solutions_2026-2.pdf#page=2).
- Model: Money transfers between C,H,M: after C gives H one pound H has thrice C; after H gives M one M has twice H; after M gives C one C has one quarter M.
- Formal target: Initial amounts 8,20,37; after both C,H give M one, ratio M/(C+H)=3/2.
- Independent proof idea: Solve the three linear equations, then evaluate the new ratio.
- File: `LeanMathProofs/Batch24/Cayley2026Q1.lean` SHA256 `d74cf718c8f000ae0e6629e6c46757ac9e897704350337ee5a9e7130fcb02750`. Audited: classify.

## Cayley2026Q3
- Official question: [paper](https://ukmt.org.uk/wp-content/uploads/2026/03/Cayley_Paper_2026.pdf#page=3); [official solution](https://ukmt.org.uk/wp-content/uploads/2026/03/Cayley_Solutions_2026-2.pdf#page=4).
- Model: Rhombus side x, adjacent sides of parallelogram x,y; collinear segment AF=z; outer trapezium perimeter 1.1×4x, parallelogram perimeter 0.9×4x. Metric model: B relative A=(u,v), F=(z,0), |AB|=y and |BF|=x.
- Formal target: y=4x/5, z=3x/5, and u=0, so AB perpendicular AF.
- Independent proof idea: Perimeters yield the 3:4:5 proportions. Squared distances subtract to force the horizontal projection u=0; no standalone synthetic geometry claim.
- File: `LeanMathProofs/Batch24/Cayley2026Q3.lean` SHA256 `fefa774cbeb2abccbabd26d1195be738f977d852c0173e1c90663cd6fd1c4bb7`. Audited: rectangle.

## Cayley2026Q4
- Official question: [paper](https://ukmt.org.uk/wp-content/uploads/2026/03/Cayley_Paper_2026.pdf#page=3); [official solution](https://ukmt.org.uk/wp-content/uploads/2026/03/Cayley_Solutions_2026-2.pdf#page=5).
- Model: Normalize B=(0,0), D=(s,0), C=(3s,0), A=(u,v), s>0. AB=AD=CD=2s. F,E midpoints of AB,AC.
- Formal target: Equal squared distances DF²=DE², making DEF isosceles.
- Independent proof idea: Equal AB and AD distances force u=s/2. Midpoints E and F are equidistant from D as their horizontal offsets are opposite.
- File: `LeanMathProofs/Batch24/Cayley2026Q4.lean` SHA256 `4d43498ee8e38af2b32d978785f09a2bec6487f90501cc79fd5c915774b03a26`. Audited: isosceles.

## Hamilton2025Q1
- Official question: [paper](https://ukmt.org.uk/wp-content/uploads/2025/03/Hamilton_2025_Paper.pdf#page=3); [official solution](https://ukmt.org.uk/wp-content/uploads/2025/03/Hamilton_2025_Solutions.pdf#page=2).
- Model: Water tank with base area x and three cylinder cross-sections y>0; initially height h, removing columns reduces heights h−50 and h−80. Same volume v in all stages.
- Formal target: x=6y, h=200, v=600y and final drop 20.
- Independent proof idea: Eliminate hy by taking linear combinations of the three volume equations; cancel positive y. Substitute in no-column water height.
- File: `LeanMathProofs/Batch24/Hamilton2025Q1.lean` SHA256 `7bd8e2f32b352c98b95512eee583ce1ddf03a5a32cea37a8888db256910b8885`. Audited: classify.

## Hamilton2025Q3
- Official question: [paper](https://ukmt.org.uk/wp-content/uploads/2025/03/Hamilton_2025_Paper.pdf#page=3); [official solution](https://ukmt.org.uk/wp-content/uploads/2025/03/Hamilton_2025_Solutions.pdf#page=4).
- Model: Parallelogram ABCD, X on BC. Given angle equality identifies ABX and ADC as similar, with AX:AC=5:7. Model uses resulting side equations for scale factor 5/7, opposite sides equal and BC=BX+XC.
- Formal target: CX:XB=24:25.
- Independent proof idea: The two similarity relationships show AD=(7/5)AB and AB=(7/5)BX. Subtract BX from BC=AD.
- File: `LeanMathProofs/Batch24/Hamilton2025Q3.lean` SHA256 `425f73f73d0b039e218fcb630b44683540a70bbc80d628128ad7abc3e3383bd2`. Audited: ratio.

## Hamilton2025Q4
- Official question: [paper](https://ukmt.org.uk/wp-content/uploads/2025/03/Hamilton_2025_Paper.pdf#page=3); [official solution](https://ukmt.org.uk/wp-content/uploads/2025/03/Hamilton_2025_Solutions.pdf#page=5).
- Model: Four-digit PIN digits 1–9; rotated reading equals 2025 plus k times original for positive integer k.
- Formal target: Unique original PIN1817, multiplier4, inverted value9293.
- Independent proof idea: Sum original and inverted values is11110, so (k+1)x=9085. From x≥1111 derive k≤7. Enumerate and verify.
- File: `LeanMathProofs/Batch24/Hamilton2025Q4.lean` SHA256 `8dc0697cfce3b6d8f40f8c67eb358f9f8955f0fe5939b05c1106edbd9725017a`. Audited: classify.

## Hamilton2026Q2
- Official question: [paper](https://ukmt.org.uk/wp-content/uploads/2026/03/Hamilton_Paper_2026.pdf#page=3); [official solution](https://ukmt.org.uk/wp-content/uploads/2026/03/Hamilton_Solutions_2026-2.pdf#page=4).
- Model: Rational x strictly between 0 and 1. Function is fractional part of x². Equal fractional parts at 20+x and 26−x.
- Formal target: Exactly x=m/92 for integer m=1..91, with 91 distinct solutions.
- Independent proof idea: The difference of the squares is 92x−276. Fractional parts agree exactly when this is an integer; solve and bound m.
- File: `LeanMathProofs/Batch24/Hamilton2026Q2.lean` SHA256 `b90383374e080c7d7497115a99477763b1c7f18c039cf82b75269a821956b27d`. Audited: classify, count, index_injective.

## Hamilton2026Q5
- Official question: [paper](https://ukmt.org.uk/wp-content/uploads/2026/03/Hamilton_Paper_2026.pdf#page=3); [official solution](https://ukmt.org.uk/wp-content/uploads/2026/03/Hamilton_Solutions_2026-2.pdf#page=9).
- Model: Fractions x/a+b/x sum to 2 for positive integers x,a,b, and still sum to 2 when x is replaced in both places by x+10.
- Formal target: Only x=20,a=25,b=24; fractions are 4/5 and 6/5.
- Independent proof idea: Cross-multiply, subtract equations to get a=x+5 and ab=x(x+10); hence a(a−b)=25. Since a>5, a=25 then solve.
- File: `LeanMathProofs/Batch24/Hamilton2026Q5.lean` SHA256 `63711b3f982460c475d56a13f6786f93c5399cae0d731da0a0a3e7c96d4e0df5`. Audited: classify, fractions, attainable.

## Maclaurin2024Q1
- Official question: [paper](https://ukmt.org.uk/wp-content/uploads/2024/03/Maclaurin-Mathematical-Olympiad-2024-Question-Paper-1.pdf#page=3); [official solution](https://ukmt.org.uk/wp-content/uploads/2024/03/Maclaurin-2024-Solutions.pdf#page=2).
- Model: One-hour cycling challenge; first 1 km in t minutes, next 15 km in 36 minutes; both predictions d of remaining distance based on average speed agree.
- Formal target: t=12 minutes, remaining distance d=4 km.
- Independent proof idea: Cross-multiply predictions, eliminate d using the fact t>0 and t+36>0, factor into (t−12)²=0.
- File: `LeanMathProofs/Batch24/Maclaurin2024Q1.lean` SHA256 `5954ce21445401838ca36e04115b78737faadf9b4d21d329a258c6125643466e`. Audited: classify.

## Maclaurin2024Q2
- Official question: [paper](https://ukmt.org.uk/wp-content/uploads/2024/03/Maclaurin-Mathematical-Olympiad-2024-Question-Paper-1.pdf#page=3); [official solution](https://ukmt.org.uk/wp-content/uploads/2024/03/Maclaurin-2024-Solutions.pdf#page=3).
- Model: Unordered distinct integers m<n in [−100,100] with m+n>mn.
- Formal target: Exactly 10199 unordered pairs; m≤1≤n equivalence.
- Independent proof idea: Integer factor inequality (m−1)(n−1)≤0 iff m≤1≤n. Count the two disjoint classes m≤0,n≥1 and m=1,n≥2.
- File: `LeanMathProofs/Batch24/Maclaurin2024Q2.lean` SHA256 `24fabd08ae01d7621fe6d953fc470eddbcf123070b25db3619b92580ca6f1e89`. Audited: classify, membership, count.

## Maclaurin2024Q5
- Official question: [paper](https://ukmt.org.uk/wp-content/uploads/2024/03/Maclaurin-Mathematical-Olympiad-2024-Question-Paper-1.pdf#page=3); [official solution](https://ukmt.org.uk/wp-content/uploads/2024/03/Maclaurin-2024-Solutions.pdf#page=6).
- Model: Similar right triangles short sides a,b (smaller) and a+1,b+5 (larger). Similarity matches proportional legs, or swaps matching when orientation reversed; both increase named legs. Area difference 8.
- Formal target: Exactly smaller leg pairs (11/10,11/2) or (2,1), according to the two possible similarity correspondences; converse witnesses.
- Independent proof idea: Area gives 5a+b=11; direct matching gives b=5a, swapped gives a(a+1)=b(b+5). Solve the linear or quadratic equations.
- File: `LeanMathProofs/Batch24/Maclaurin2024Q5.lean` SHA256 `7307ccc72341d0bb87f0e4991fd4e87e84549de21c9ec2c0c516d4e125f2a0e0`. Audited: classify, attainable.

## Maclaurin2025Q1
- Official question: [paper](https://ukmt.org.uk/wp-content/uploads/2025/03/Maclaurin_2025_Paper.pdf#page=3); [official solution](https://ukmt.org.uk/wp-content/uploads/2025/03/Maclaurin_2025_Solutions.pdf#page=2).
- Model: Cuboid height10, square base x², cylindrical tank area360. Water initially depth10, on side depth9.
- Formal target: x=12, water volume2160, no box water depth6; further drop3.
- Independent proof idea: Equal volume yields (x−12)(x+3)=0; positivity excludes −3.
- File: `LeanMathProofs/Batch24/Maclaurin2025Q1.lean` SHA256 `5c9dd8bf80fa5d3e620d8ba54bec5c3eac6ba2b3ddc690d0cb44fbb698c8e0ff`. Audited: classify.

## Maclaurin2025Q5
- Official question: [paper](https://ukmt.org.uk/wp-content/uploads/2025/03/Maclaurin_2025_Paper.pdf#page=3); [official solution](https://ukmt.org.uk/wp-content/uploads/2025/03/Maclaurin_2025_Solutions.pdf#page=6).
- Model: Positive m,n with m dividing n+20 and n dividing m+25.
- Formal target: Maximum m+n=115 at (45,70).
- Independent proof idea: Write n+20=pm, m+25=qn with p,q≥1; then 45=(p−1)m+(q−1)n. If both ≥2, m+n≤45; otherwise one factor equal 1 gives bound and witness.
- File: `LeanMathProofs/Batch24/Maclaurin2025Q5.lean` SHA256 `fe005508dd4d8692b7835564680afc3b0228975ce1f85d6f96655063d89bbca0`. Audited: bound, attained.

## Maclaurin2026Q2
- Official question: [paper](https://ukmt.org.uk/wp-content/uploads/2026/03/Maclaurin_Paper_2026.pdf#page=3); [official solution](https://ukmt.org.uk/wp-content/uploads/2026/05/Maclaurin_Solutions_2026.pdf#page=3).
- Model: Unit square with right triangle of perpendicular legs x<y cut off. Remaining area and perimeter each 29/30 of original. z denotes hypotenuse.
- Formal target: x=1/6,y=2/5 and z=13/30.
- Independent proof idea: Area gives xy=1/15, perimeter z=x+y−2/15; Pythagoras yields a fixed sum x+y. Factor to select smaller root.
- File: `LeanMathProofs/Batch24/Maclaurin2026Q2.lean` SHA256 `46f43087f782319250fa68cdfbfc556b21cf94b3619afb7ad162f17b702d1dcc`. Audited: classify.

## Maclaurin2026Q5
- Official question: [paper](https://ukmt.org.uk/wp-content/uploads/2026/03/Maclaurin_Paper_2026.pdf#page=3); [official solution](https://ukmt.org.uk/wp-content/uploads/2026/05/Maclaurin_Solutions_2026.pdf#page=6).
- Model: Isosceles trapezium normalized AE=1, ED=7, BC=9, EB=3, AB=k. A=(0,0), E=(1,0), D=(8,0), B=(u,h), C=(u+9,h).
- Formal target: AB=k=√7.
- Independent proof idea: Equal sloping sides force u=−1/2; squared EB fixes h²=27/4. Then k²=7; positive root is √7.
- File: `LeanMathProofs/Batch24/Maclaurin2026Q5.lean` SHA256 `360f8ce573f2ca7cdeca8534f9da9a70a7b3a0884c4f997922c9b109ce6ddc69`. Audited: classify.


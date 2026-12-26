# COMC 2018 B3: a local numeric typo in the official solution

**Source:** Canadian Mathematical Society, [COMC 2018 official solutions, January 17, 2019, PDF p.7, B3](https://cms.math.ca/wp-content/uploads/2024/06/comc2018-official-solutions-en.pdf#page=7). We visually checked the example list following the proof.

For the doubling sum D(a,k)=a(2^k−1), the official note's second example prints D(3225,2)=3255+6510=9765. Its right-hand addition is correct; the left-hand argument should be 3255, because D(3225,2)=9675, while D(3255,2)=9765. The final answer 9765 and its least-common-multiple argument are unaffected.

The [checked main module](../LeanMathProofs/Batch15/COMC2018B3.lean) verifies the full contest result and the two exact computations in its separate theorem `source_typo`. This is a local typographic correction to the identified document, not a refutation of the official solution or a separate counted item.

中文：官方解答示例中的3225应为3255，最终答案9765不变。

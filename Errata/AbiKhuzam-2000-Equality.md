# Abi-Khuzam (2000): boundary equality cases in Proposition 2

**Source:** Faruk F. Abi-Khuzam, *A trigonometric inequality and its geometric applications*, Mathematical Inequalities & Applications 3(3), 437–442 (2000), [DOI 10.7153/mia-03-43](https://doi.org/10.7153/mia-03-43), [printed p.439, Proposition 2](https://files.ele-math.com/articles/mia-03-43.pdf#page=3). The original typeset page was visually checked. The identity and nonnegative-variable inequality are correct; the equality restriction is too strong at the boundary.

Define L=2a²(b+c)²+2b²(c+a)²+2c²(a+b)² and R=(a+b+c)(a+b)(b+c)(c+a). The source correctly establishes L−R=−ab(a−b)²−bc(b−c)²−ca(c−a)². For nonnegative a,b,c this gives L≤R. The accompanying assertion restricts equality to a=b=c, although (a,b,c)=(1,1,0) yields L=R=4.

**Exact corrected equality condition:** for every pair of nonnegative entries, at least one of the pair is zero or the two are equal. Equivalently, all strictly positive entries, if any, have the same value. This includes all-zero triples, any triple with a single positive entry, and permutations of (t,t,0) and (t,t,t) with t>0. Since each of the three weighted squares is nonnegative, their sum is zero exactly when all are zero. Each term ab(a−b)² vanishes precisely when a=0, b=0, or a=b, and similarly for the other two terms. In the strictly positive case equality reduces to the original a=b=c statement.

**Lean evidence:** [AbiKhuzamEquality.lean](AbiKhuzamEquality.lean) proves the exact identity, inequality, corrected iff, positive-only iff, and the counterexample. This is an independent local equality-clause correction, not a refutation of subsequent positive-variable results, not an author-endorsed corrigendum, and not an additional main module. Focused public searches for title/DOI and correction/erratum on 2026-12-26 located no matching official correction.

中文：原刊命题2的代数恒等式和非负变量不等式正确，但等号条件遗漏零边界，例如 (1,1,0) 使两边均为4。正确等号条件为所有严格正的变量彼此相等（零变量可以存在）。严格正的情形仍恰为 a=b=c。Lean 已验证充要条件、反例和原不等式。

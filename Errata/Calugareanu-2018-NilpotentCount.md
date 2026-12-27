# Trivial-extension nilpotent count — local source correction, not a main theorem

Grigore Călugăreanu, Rings with very few nilpotents, An. Ştiinţ. Univ. Al. I. Cuza Iaşi, Mat. (N.S.) 64(1) (2018), 145–149, §3 Example, p147. [Author-hosted primary PDF, physical page 3](https://math.ubbcluj.ro/~calu/3ni.pdf#page=3). Rendered physical page (printed p147) visually inspected; source PDF SHA256 345be1fc0d71a9f290f350d940cf6e472ea82ec05cc623327b6f67a42467a0d2. The text specifies T(ℤ,ℤ_(p^k)) with k=2, p=2 or p=3, and claims exactly two and three nilpotents respectively.

For n>0, source multiplication (r,m)*(s,u)=(rs,ru+sm) on ℤ×ℤ_n: every power's first coordinate is r^j. Nilpotence implies r^j=0 in ℤ, hence r=0. Conversely every (0,m) squares to zero, so the nilpotent set including zero is bijective to ℤ_n and has cardinal n. With printed k=2, p=2,3 the counts are 4 and 9, not 2 and 3. Taking k=1 gives corrected counts 2 and 3.

The strict Lean file models the exact pair multiplication and power, proves the first-coordinate invariant, nilpotence equivalence, counting bijection and both exact counterexamples plus corrected counts. Five standard-only axioms audits. Local correction concerns cardinalities and parameter only, no claim about all other example properties, indecomposability/full classification, or author misconduct. No PDF or image reproduced in release.

[Strict Lean companion](TrivialExtensionNilpotentCountErratum.lean).

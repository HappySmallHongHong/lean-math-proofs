# Nonvacuity and small-case sanity
These examples are supplementary checks, not replacements for universally quantified Lean proofs. Exact integer checks for the Schwab and Cereceda examples were independently evaluated with Python integer recurrence/binomial arithmetic.

- Bradshaw: source Table 1 has the compatible primes 71,1609,349,491: pq=114239, rs=171359, p+q=1680=2(r+s), 2rs=3pq+1; arithmetic derivatives are 1680 and 840 respectively. Thus the hypotheses of the commutation statement hold for the standard arithmetic derivative and its odd input is nonvacuous. Products are 2 modulo 3 and pq is 3 modulo 4; the factor residues are 2,1,1,2 mod 3 and 3,1 mod 4.
- Shakov: root (1,0), left (1,1), right (2,1) all satisfy the invariant; the source integer-pair tree is represented inductively using its exact child formulas.
- Pawelski/Szepietowski Lemmas 3–4: on a one-element ground set, the family of subsets containing that element is linked, maximal, upset, and exactly one of each complement pair is present. Lemma 17: with three coordinates the majority predicate is true exactly on subsets of size ≥2, and is complement-self-dual and permutation invariant.
- Schwab: a=b=1, n=3 gives F=[0,1,1,2,3,5,8,13,21], L=[2,1,3,4,7,11,18,29,47]. Discriminant identity gives 15 on both sides (Cor.4); weighted Lucas odd/even sums are 21 and 12 (Thm5a); weighted Fibonacci even/odd sums are 6 and 9 (Thm10a), so cross-multiplied values are 30 and 45. Cor.11 product is 2·3=6. Thm12 with c=2 gives weighted sum 8, denominator 1 and numerator 16−6−2=8.
- Park: f(n)=n on positive integers (cast to complex) meets all source assumptions and satisfies f(2)≠0. The proof uses all needed coprime multiplication and T2 membership witnesses.
- Prunescu/Shunia: A=10, B=7, C=5. For a=−3 the first formula gives 3; for a=2 the second gives 4. Both strict bounds hold and B does not divide A.
- Greene/Higgins: G=Z/2, S empty and z=1, the one-element list is a perfect 1-cover. Adding z alternates the support counts 1,0,1,0, as claimed.
- Orozco: s=t=1, n=3, Fibonacci triangular value F3·F4=6. The weighted cubic sum is 1+3+32=36; both sides are 36.
- Coons Lemma 5: (ab)^ω has a(n)=2n, b(n)=2n+1 and constant relative position 1 in zero-based occurrence indices. Lemma 39: m=1,n=0 gives the Fibonacci substitution matrix [[1,1],[1,0]]; eigenvalues τ,τ' are real roots and the determinant equation characterizes them.
- Cori/Hetyei: n=3, g=1, σ=(123), α=(132) give a reduced unicellular hypermonopole, with one cycle in each of σ, α and α⁻¹σ. The bound reads 3≤3≤4.
- Ta: A=Z/5, u=v=2, a=1, y=3, x=1 gives b=2 using b=ya+(1−u)x; y is a unit and the affine conjugacy formula witnesses the orbit condition.
- Cereceda: for n=3, k=2 the two full identities give equal integer sides 252 (Lemma 4), and 70 after cross multiplying Lemma 7.

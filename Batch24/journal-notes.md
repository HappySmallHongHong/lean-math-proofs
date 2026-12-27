# B24 Journal source notes (20 modules)

The actual Lean statement defines each scope. A named result or explicitly scoped source-specific consequence is reproduced, not a claim to formalize the entire paper.

## AffineFixedDivisorInvolution

Sergiy Koshkin; Jaeho Lee, *The Affine Group of Integers Modulo n: Conjugacy Classes and Representations*. [Lemma 2](https://math.colgate.edu/~integers/aa143/aa143.pdf#page=7).

Write n=d e; the condition n | (a−1)d becomes e | a−1 by cancellation. Complementary divisors are positive, divide n, and taking the complement twice recovers d. This supplies the two directions of the divisor bijection.

**Public prior:** No equivalent completed proof found; source and author searches.

## ArithmeticGCDRemainder

Mihai Prunescu; Joseph M. Shunia, *Arithmetic-Term Representations for the Greatest Common Divisor*. [Lemma 3](https://math.colgate.edu/~integers/aa96/aa96.pdf#page=2).

Because B does not divide A, the remainder of −A modulo B equals B−(A mod B). This is B(A/B+1)−A. Reduce modulo C using B=1 and A=0 modulo C. The final remainder does not wrap because (A/B) mod C differs from C−1.

**Public prior:** ATLAS related GCD-term series, not the same modular identity; no completed direct proof located.

## ArithmeticPolygonParametrization

Jack Anderson; Amy Woodall; Alexandru Zaharescu, *Arithmetic Polygons and Sums of Consecutive Squares*. [Parameterized solutions p.3; Theorem 2 existence part p.4](https://math.colgate.edu/~integers/aa1/aa1.pdf#page=3).

Set a=2k²+k−1, b=2k²+2k, c=2k²+3k. Direct polynomial expansion proves P(a)+P(c)=2P(b) where P is six times the square pyramidal number. The gap is 2k+1, so every odd N≥3 is attained. Does not claim the infinite family for each fixed N or geometric polygon reconstruction.

**Public prior:** ATLAS theorem_wanted soCS_odd_span line 102 includes broader infinite family; basic numeric example completed, not full parameter construction.

## ArithmeticProgressionPolynomial

Hiroaki Kakuma, *Irreducibility of Polynomials with Coefficients in a Positive Arithmetic Progression*. [Lemma 1 and equation (2)](https://math.colgate.edu/~integers/aa92/aa92.pdf#page=3).

Use Horner recursion A_(m+1)=x A_m + a+(m+1)d. Multiplication by (x−1)² cancels interior second differences and leaves four endpoint terms. If A_m(z)=0 or z=1, factor z^(m+1) and divide by the explicit nonzero denominator.

**Public prior:** ATLAS theorem_wanted arithProgPoly_mul_sub_one_sq line 93 and arithProgPoly_root_pow_eq line 105.

## ArithmeticResidueAvailability

Florian Pausinger, *Counting Appearances of Integers in Sets of Arithmetic Progressions*. [Lemmas 3–4, counting recurrence for free and available elements; product-table realization](https://math.colgate.edu/~integers/aa50/aa50.pdf#page=6).

Adding a distinguished residue raises the old occurrence count by one. Free pairs are exactly old zero-count rows times non-distinguished residues. Available pairs are the disjoint union of zero-count rows with the distinguished residue and old available rows with all other residues. Counting proves both recurrences on the CRT coordinate table; no determinant or CRT theorem claimed in this module.

**Public prior:** No equivalent completed source-specific recurrence proof found.

## CloseFactorizationDeterminants

Tsz Ho Chan; Laura Holmes; Michael Liu; Jose Villarreal, *Numbers with Four Close Factorizations*. [Lemmas 2–3](https://math.colgate.edu/~integers/aa141/aa141.pdf#page=5).

Define D_ij=a_i b_j−a_j b_i. Expanding yields the two determinant identities. Positive D_32 and a_1 force D_31 a_2>D_21 a_3; given increasing positive a and D_21>0, D_31>D_21.

**Public prior:** No equivalent completed proof found; distinct from previous Chan powerful-number work.

## CloseFactorsPellObstruction

Tsz Ho Chan; Laura Holmes; Michael Liu; Jose Villarreal, *Numbers with Four Close Factorizations*. [Lemma 10](https://math.colgate.edu/~integers/aa141/aa141.pdf#page=9).

If pK x²−M y²=pτ with p prime not dividing M, primality forces p|y. Write y=pz and cancel p. Multiplying by K gives (Kx)²≡Kτ modulo p, contradicting the nonsquare hypothesis.

**Public prior:** No equivalent completed proof found; a different result from determinant identities.

## EvenPowerPermutationSwap

Jean-Christophe Pain, *Maxima of Partial Sums over the Symmetric Group*. [Theorem 1 proof, two-image exchange inequality, pp.2–3](https://math.colgate.edu/~integers/aa125/aa125.pdf#page=2).

Given i<j and a<b, the two original differences i−a and j−b are complementary convex combinations of the swapped outer pair i−b,j−a. Apply convexity twice and sum. The argument works for every convex cost, including even powers; no global permutation optimum or Bernoulli expansion claimed.

**Public prior:** Trureturing PainCubicMaximum concerns cubic maximum (odd power), not this convex exchange. No direct completed proof found.

## ExponentGridAntichain

Béla Bollobás; Diego Marques, *Divisibility Chains and Antichains for P-Smooth Invariant Factors*. [Theorem 2 elementary exponent-coordinate antichain bound](https://math.colgate.edu/~integers/aa152/aa152.pdf#page=5).

Projection onto the first r of r+1 coordinates is injective on an antichain: identical first coordinates force comparability by the final coordinate. Since there are (M+1)^r possible projections, the bound follows directly. This is the source elementary finite coordinate bound, not the sharper Sperner rank bound or exponent-encoding construction.

**Public prior:** No direct completed proof found; broad public antichain/Dilworth results differ.

## FermatResiduePropagation

Jiří Kláska, *Fermat Numbers Modulo a Prime*. [Lemma 4(i)–(ii)](https://cs.uwaterloo.ca/journals/JIS/VOL28/Klaska/klaska22.pdf#page=2).

Subtract the added one from the congruence of F_i=2^(2^i)+1. Raise both sides to 2^t; add one back and obtain congruence at every later offset. If a repetition occurred before a nonrepeating later index, propagation would contradict that later nonrepetition.

**Public prior:** No direct completed source-specific proof found.

## GeneralizedFibonacciGCD

Nicholas Smirnov, *Finite Divisibility Runs Between Generalized Fibonacci and Tribonacci Sequences*. [Lemma 2](https://math.colgate.edu/~integers/aa122/aa122.pdf#page=5).

For all integer a,b, gcd(a+b,b)=gcd(a,b) by mutual divisibility. Apply it along the recurrence to preserve the consecutive gcd; a step of the same identity also proves the gap-two gcd. Index starts at zero.

**Public prior:** ATLAS theorem_wanted int_gcd_gibonacciNumber_sub_two line 49.

## GeneratingFunctionIntegerOrbit

Luu Ba Thang; Nguyen Duy Nguyen, *Integer Values of Generating Functions for a Type of Second-Order Linear Recurrence Sequence*. [Lemma 6, homogeneous divisibility form (Lemma 4 congruence supplied)](https://cs.uwaterloo.ca/journals/JIS/VOL28/Thang/thang16.pdf#page=5).

Let D=s²−prs−r². The source congruence is D|bs+ar. Under coprimality of s,D, Bézout cancels s from divisibility of the two transformed numerators. The new denominators both equal −D, so both evaluations are integers. This proves the core arithmetic implication; it assumes the source congruence and coprimality directly rather than deriving them from integer evaluation and gcd(r,s).

**Public prior:** ATLAS theorem_wanted secondOrderGenValue_neighbors_integer line 36, explicitly ready to prove.

## GreedyDivisorStep

Scott D. Hughes, *Sums of Distinct Divisors of Factorials*. [Lemma 1 nonterminal numerical inequalities](https://math.colgate.edu/~integers/aa140/aa140.pdf#page=3).

Assume 0<d<R<b≤2d. The next remainder R−d is smaller than d. The standard log inequality log(d/b)≤d/b−1 gives (b−d)/b≤log(b/d), and a direct nonnegative-product comparison gives R−d≤2R(b−d)/b. This is the exact greedy estimate, not the asymptotic factorial result.

**Public prior:** Erdős Problems library remarks about theorem proof, not a completed Lean proof of the exact local estimate.

## HeightFactorizationMax

Hartosh Singh Bal, *Completely Additive Height Functions: Profile Laws, Matula Bounds, and Inverse Growth*. [Proposition 4](https://math.colgate.edu/~integers/aa116/aa116.pdf#page=8).

Bertrand proves by induction that the prime indexed i from zero is at most 2^(i+1). Hence any completely additive function that associates prime p_i with i+1 satisfies m≤2^H(m), inductively on prime products. H(2^n)=n, so 2^n attains the greatest integer at that height. Also formalized the finite exp-vector product estimate.

**Public prior:** ATLAS theorem_wanted isGreatest_primeIndexHeight_level line 176.

## MaxMinGeneralizedEigenspace

Jorma K. Merikoski; Pentti Haukkanen; Antonio Sasaki; Timo Tossavainen, *On Generalized Eigenvalues of MAX Matrices to MIN Matrices and LCM Matrices to GCD Matrices*. [Theorem 1 proof, exact −1 eigenspace equation](https://cs.uwaterloo.ca/journals/JIS/VOL28/Tossavainen/tossa12.pdf#page=3).

Since max(s_i,s_j)+min(s_i,s_j)=s_i+s_j, each row sum applied to v is s_i Σv_j+Σs_j v_j. Two distinct s_i force both sums zero; the converse is immediate. Exact characterization of the −1 kernel; no rank/dimension or other eigenvalues claimed.

**Public prior:** No direct completed proof found.

## NicomachusOddBalanced

Seon-Hong Kim; Kenneth B. Stolarsky, *A Balanced Three or More-term Generalization of Nicomachus’ Identity*. [Theorem 1 equation (7), odd case over ℝ](https://math.colgate.edu/~integers/aa98/aa98.pdf#page=5).

Translate source odd cube sum L_(m+1,o), square R_(m+1,o), and P_(m,o) with zero-based sums. Base m=0 holds; when m increases by one, peel off the three final summands and expand the triangular-number difference. The exact polynomial identity follows by induction.

**Public prior:** ATLAS theorem_wanted nicomachusLOdd_sub_ROdd_succ_eq line 120; Trureturing refutes a separate continued-fraction remark, not this identity.

## SquareTriangularExchange

Mingyu Kim; Poo-Sung Park, *An Additive Uniqueness Pair of Sets for Multiplicative Functions: Squares and Triangular Numbers*. [Lemma 1 and local consequence in proof of Lemma 2, pp.2–3](https://math.colgate.edu/~integers/aa103/aa103.pdf#page=2).

The triangular function t_n=n(n+1)/2 has even numerator. Expand twice the identity n²+t_(n−2)=(n−1)²+t_n. Applying any source square-triangular-additive function to both sides for n≥3 gives the exchange of function differences, without claiming the entire multiplicative classification.

**Public prior:** ATLAS theorem_wanted sq_add_triangular_sub_two_eq line 36.

## ThirdOrderNullDivisors

E. L. Roettger; H. C. Williams, *Some Observations Concerning a Statement of Marshall Hall, Jr.*. [Lemma 2, explicit prime-local recurrence hypotheses](https://math.colgate.edu/~integers/aa130/aa130.pdf#page=4).

Assume p divides P₂,P₃ but not T₁ or P₁T₂. Modulo p the recurrence reduces to T_(k+3)≡P₁T_(k+2). If p divides a later term, primality forces division of P₁ or previous term, contradicting initial hypotheses by induction. This is the exact non-null-divisor claim conditional on the local sufficient hypotheses.

**Public prior:** No direct completed proof found.

## ValuationOneLiftUnique

Krishnan Rajkumar; Shubham, *On the Distribution of Points of Valuation 1 for a Polynomial in Two Variables*. [Proposition 1](https://math.colgate.edu/~integers/aa82/aa82.pdf#page=8).

Prove exact polynomial Taylor expansion g(r+h)=g(r)+h g′(r)+h² q by polynomial induction. For h=p k with g(r) divisible by p, two lifts divisible by p² imply p divides (u−v)g′(r). If derivative is nonzero modulo p, primality yields u≡v modulo p. The canonical range forces equality; if no root mod p no lift exists.

**Public prior:** ATLAS theorem_wanted card_lift_padicVal_gt_one_le_one line 45.

## WeightedFibonacciLucasAddition

Vladimir V. Kruchinin; Maria Y. Perminova, *Identities and Hadamard Product of the Generalized Fibonacci, Lucas, Catalan, and Harmonic Numbers*. [Proposition 1 (p.5) and Theorem 2 (p.6), distinct real Binet roots](https://cs.uwaterloo.ca/journals/JIS/VOL28/Perminova/perm3.pdf#page=6).

Expand two Binet powers to prove 2F_(m+n)=F_m L_n+L_m F_n. Reflect i↦n−i in the weighted sum with symmetric weights T. Add the equal reflected sum, apply the first identity pointwise, and cancel two.

**Public prior:** ATLAS theorem_wanted two_mul_lucasU_add line 60; related weighted source statement; no complete match found.

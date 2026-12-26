# Batch 10 — ten discrete mathematics propositions

Prepared 2026-12-26. All ten original statements appeared in *Crux
Mathematicorum* (Canadian Mathematical Society educational problem-solving
journal, ISSN 1496-4309), 2021. The propositions below are independently
restated, covered by newly authored Lean code. These are mathematical
exercise formalizations, not new mathematical discoveries or new
research-journal theorems.

| Module | Primary source and earlier provenance | Exact mathematical scope and method |
|---|---|---|
| CruxMA124 | [47(5), p.225, MA124](https://cms.math.ca/wp-content/uploads/2021/06/CRUXv47n5-b.pdf#page=8); [solution 47(10), pp.479–480](https://cms.math.ca/wp-content/uploads/2021/12/Wholeissue_47_10.pdf#page=9). Inspired by Nova Scotia Math League 2014–2015, Game1 TeamQ9. | Exactly 99 distinct five-digit decimal integers made from digits 1,2,3, successive digits differ by at most1. Encode all 3⁵ possible fixed-length words, filter four neighbor conditions, Finset image and kernel count. Exact membership equivalence. |
| CruxMA125 | [47(5), p.225, MA125](https://cms.math.ca/wp-content/uploads/2021/06/CRUXv47n5-b.pdf#page=8); [solution 47(10), p.480](https://cms.math.ca/wp-content/uploads/2021/12/Wholeissue_47_10.pdf#page=10). Earlier 2009 Alberta High School Mathematics Competition Part II P2. | For positive integers a<b, exactly 1/100 of the integers a² through b² inclusive are squares iff (a,b) is one of (99,100),(65,68),(51,60),(49,60),(35,68),(1,100). Prove square-image membership and cardinality b+1−a, algebraic classification 100(b−a+1)=b²−a²+1. Factor (b−a)(b+a−100)=99, finite positive divisor check and solve linear systems. |
| CruxMA126 | [47(6), p.275, MA126](https://cms.math.ca/wp-content/uploads/2021/07/CRUXv47n6-b.pdf#page=5); [solution 48(1), p.6](https://cms.math.ca/wp-content/uploads/2022/01/Wholeissue_48_1.pdf#page=7). Originally Manitoba Mathematical Competition 2013 Q8b (adapted wording). | Exactly 25 ordered quintuplets of distinct nonzero digits (A,B,C,X,Y) satisfy ABC−CBA=1XY. Rearrange 99(A−C)=100+10X+Y; bounds force A=C+2,X=9,Y=8. Construct all (C,B) in 1..5 × 1..7 with B distinct from C,C+2; image, membership iff and kernel count. |
| CruxMA130 | [47(6), p.275, MA130](https://cms.math.ca/wp-content/uploads/2021/07/CRUXv47n6-b.pdf#page=5); [solution 48(1), p.9](https://cms.math.ca/wp-content/uploads/2022/01/Wholeissue_48_1.pdf#page=10). Originally 2009 Alberta High School Mathematics Competition Part II P5. | Infinitely many positive k admit k^k=a³+b³ for positive natural a,b. Prove unboundedness: for arbitrary N, t=3N+2, k=2t³>N, k=3m+1, take a=b=t k^m. Explicit modular and exponent proof; unbounded set is infinite. |
| CruxMA131 | [47(7), p.326, MA131](https://cms.math.ca/wp-content/uploads/2021/09/CRUXv47n7-b.pdf#page=4), proposer Ed Barbeau; [solution 48(2), p.63, printed under MA132](https://cms.math.ca/wp-content/uploads/2022/02/Wholeissue_48_2.pdf#page=7). | For positive m and center c>m, the consecutive positive integers c−m,…,c+m satisfy sum of smallest m+1 equals sum of largest m iff c=m(m+1), equivalently smallest m². Pair upper/lower terms; induction gives difference m(m+1), so balance exactly the claimed center. |
| CruxMA132 | [47(7), p.326, MA132](https://cms.math.ca/wp-content/uploads/2021/09/CRUXv47n7-b.pdf#page=4), proposer Nguyen Viet Hung; [solution 48(2), p.64, printed under MA133](https://cms.math.ca/wp-content/uploads/2022/02/Wholeissue_48_2.pdf#page=8). | Positive integer solutions x²−2x+29=7^x y iff x=1,y=4. Formal equality x²+29=7^x y+2x avoids natural subtraction. Inductively prove x²+29<7^x for x≥2, contradict y≥1, handle x=1. |
| CruxMA134 | [47(7), p.326, MA134](https://cms.math.ca/wp-content/uploads/2021/09/CRUXv47n7-b.pdf#page=4); [solution 48(2), pp.64–65, printed under MA135](https://cms.math.ca/wp-content/uploads/2022/02/Wholeissue_48_2.pdf#page=9). Originally Irish Maths Teachers’ Association π Quiz 2017 Round8 Q2. | Eight disjoint Venn region cardinalities model eighty students, basketball30/rugby26/hockey28, BR12/RH8/triple4, none twice BH-only. Integer linear arithmetic gives BH-only16 and exactly-one-sport total16, uniform probability1/5. |
| CruxMA135 | [47(7), p.327, MA135](https://cms.math.ca/wp-content/uploads/2021/09/CRUXv47n7-b.pdf#page=5), submitted by Ed Barbeau from correspondence with Harold Reiter; [solution 48(2), pp.65–66, printed under MA136](https://cms.math.ca/wp-content/uploads/2022/02/Wholeissue_48_2.pdf#page=9). | Decimal alphametic SETA−ATES=EAST with S>E>T>A, all four numbers four-digit (A>0). Unique (S,E,T,A)=(7,6,4,1); equality written as addition; bounded case split of S,E plus integer arithmetic and witness. |
| CruxMA136 | [47(8), p.372, MA136](https://cms.math.ca/wp-content/uploads/2021/10/Wholeissue_47_8-1.pdf#page=5), proposer Ed Barbeau; [solution 48(3), p.123](https://cms.math.ca/wp-content/uploads/2022/03/Wholeissue_48_3.pdf#page=9). | For positive m and center c>m, balance of **squares** of smallest m+1 and largest m of consecutive positive integers c−m,…,c+m iff c=2m(m+1), i.e. smallest 2m²+m. Pair square differences, inductive formula 2cm(m+1); divide by positive c (factor equation). Distinct from MA131 linear sums. |
| CruxMA145 | [47(9), p.412, MA145](https://cms.math.ca/wp-content/uploads/2021/11/CRUXv47n9.pdf#page=5); [solution 48(4), p.189](https://cms.math.ca/wp-content/uploads/2022/04/Wholeissue_48_4.pdf#page=9). Originally 2010 Alberta High School Mathematics Competition Part I P16. | For integer n, (2n+1) divides n³−3n+2 iff n∈{−14,−5,−2,−1,0,1,4,13}. Polynomial combination makes 2n+1 divide27, absolute-value bound gives finite interval; exact check both directions. |

The 48(2) solution section cites the original 47(7) set, but its displayed
numbering is displaced by one after reprinting MA130. Original problem
identifiers in filenames are those of 47(7), and solution links are
identified by matching the mathematical statements. This is a bibliographic
qualification, not a new mathematical erratum.

## Prior-statement screen, 2026-12-26

Baseline main 8be460783837cc3c26ff6d9caf9796d571f56499 (502 main modules).
No accepted source identifier is present. Targeted local checks of pinned
mathlib and Archive, miniF2F, ProofNet, CompFiles and full combined
Lean Workbook/Workbook Plus (140,214 entries) including declarations
with missing proofs. Natural-language and normalized code fingerprints:
5-digit 1,2,3 neighbor differences; 1/100 squares between a²,b²;
ABC−CBA=1XY; infinitely many self-powers k^k sum of two cubes;
consecutive 2m+1 split sums (linear and squares); x²−2x+29=7^x y;
80 students and three sports; SETA−ATES=EAST; and divisor 2n+1 of
n³−3n+2. Full corpus regex scan had zero precise hits across ten rows.
Independent reviewer also checked the corpus, source provenance and
public searches. A broad search for MA131 found unrelated arithmetic mean
identities, for MA145 unrelated divisibility results; FormalConjectures
Erdős829 concerns counts of general representations, not the specific
self-power existence condition MA130. No exact prior statements found.

Public indexed search paired original MA numbers and earlier competition
names, years and problem identifiers in the table with Lean, GitHub,
theorem, formalization; queried mathematical formula phrases and
Trough/ATLAS, Pith/Formal Papers. Results gave original journal and
ordinary mathematical solutions, no exact public Lean statement or
proof matching these ten, including unfinished declarations.
This is bounded search evidence; nothing establishes worldwide priority.

No newly confirmed mathematical source error is claimed. Prior verified
MA176 and MA182 remain uncounted reserves, since ten new independent
items passed. Failed intermediate Lean debugging attempts in debugging/
are not accepted modules and should not be published as final results.

## Strict verification

Lean 4.19.0, mathlib c44e0c8ee63ca166450922a373c7409c5d26b00b.
All ten exact source files passed independent compilation
`lake env lean -DwarningAsError=true <absolute-file>`. MA135 final
code was first compiled under a temporary filename, then renamed
byte-for-byte; the namespace and proof are unchanged. Each corresponding
log records actual successful `#print axioms` outputs, all contained
in propext, Classical.choice and Quot.sound. Finite checks use kernel
reduction. No admitted theorem, native_decide or added global axiom.
SHA256SUMS records the ten accepted source hashes.

# Batch 08 — Discrete mathematics (10 independently authored formalizations)

Prepared 2026-12-26. Primary publication: *Crux Mathematicorum*, ISSN
1496-4309, Canadian Mathematical Society. These are educational journal
problems, not claims of newly discovered mathematics or research papers.
Statements below are our own mathematical restatements. Original article
prose, figures, and solutions are not reproduced. All Lean code is newly
written for this project. No claim of worldwide first formalization is made.

| Module | Original publication and provenance | Formal claim and method |
|---|---|---|
| CruxMA175 | [48(5), p.245, MA175](https://cms.math.ca/wp-content/uploads/2022/05/Wholeissue_48_5.pdf#page=5); [published solution, 48(10), p.589](https://cms.math.ca/wp-content/uploads/2023/01/Wholeissue_48_10.pdf#page=9). Originally 1973 Ontario Senior Mathematics Problems Competition P10; also David Santos, *Number Theory for Mathematical Contests*, Problem 286. | If p<q are successive odd primes, then 2ab divides p+q for primes a,b, so at least three prime factors counting multiplicity. Midpoint lies strictly between p,q, is composite; select a prime divisor and a prime divisor of its nontrivial quotient. |
| CruxMA217 | [49(4), p.175, MA217](https://cms.math.ca/wp-content/uploads/2023/05/Wholeissue_49_4.pdf#page=4); [solution 49(9), pp.466–467](https://cms.math.ca/wp-content/uploads/2023/11/Wholeissue_49_9_2.pdf#page=9). Earlier in WFNM [*Mathematics Competitions* 34(1), 2021 p.44, logic-question example](https://www.wfnmc.org/Journal%202021%201.pdf#page=46), South African Mathematics Olympiad history. | TWENTY+TWENTY=CRICKET has no base-ten assignment with nonzero leading digits. Proved stronger than source: no distinctness assumption required. Explicit successive column carry equations imply T≥5 even, C=1, E∈{0,5} and incompatible tens carry. |
| CruxMA218 | [49(4), p.175, MA218](https://cms.math.ca/wp-content/uploads/2023/05/Wholeissue_49_4.pdf#page=4); [solution 49(9), p.467](https://cms.math.ca/wp-content/uploads/2023/11/Wholeissue_49_9_2.pdf#page=10). Originally 1973 Ontario Senior Mathematics Problems Competition P6. | Minimum number of marked distinct non-antipodal points on a circle guaranteeing some minor arc with three other marked points is eight. Strictly increasing normalized turn coordinates encode circular order and antipodality; for eight use the first and fifth point, either minor arc qualifies. For every n<8 use n vertices of a regular heptagon and bound the eligible indices. |
| CruxMA225 | [49(5), p.233, MA225](https://cms.math.ca/wp-content/uploads/2023/06/Wholeissue_49_5-2.pdf#page=4); [solution 49(10), p.520](https://cms.math.ca/wp-content/uploads/2024/01/Wholeissue_49_10-2.pdf#page=9). Originally Fifth Annual Kansas Collegiate Mathematics Competition 2009 P2. | Label six cyclic vertices with A–F, forbid adjacent AB, CD and EF. 192 fixed-position labelings, 32 up to rotations (source convention; reflections not identified). Enumerates permutations of six labels without duplicates, filters six cyclic neighbor pairs; with A at position zero one representative per rotation. Kernel finite count. |
| CruxMA232 | [49(7), p.340, MA232](https://cms.math.ca/wp-content/uploads/2023/08/Wholeissue_49_7.pdf#page=5); [solution 50(2), pp.62–63](https://cms.math.ca/wp-content/uploads/2024/02/Wholeissue_50_2.pdf#page=7). Earlier in *Mathematics Competitions* 25(2), 2012, “Heaven and Earth”, heavenly problem 14. | There are 170 distinct integers of the form (100a+10b+c)+(100c+10b+a), 1≤a,c≤9, 0≤b≤9. Finset image of explicit digit domain, exact membership equivalence and kernel count. |
| CruxMA234 | [49(7), p.340, MA234](https://cms.math.ca/wp-content/uploads/2023/08/Wholeissue_49_7.pdf#page=5); [solution 50(2), p.64](https://cms.math.ca/wp-content/uploads/2024/02/Wholeissue_50_2.pdf#page=9), proposer Ed Barbeau. | For positive integer denominators and numerators with distinct fractions a/b,c/d<1/2, at least one of (a+1)/b+c/d or a/b+(c+1)/d is strictly below 1. Integer gaps at least one, compare denominators; equal denominators and distinct numerators give a stronger gap. Clear denominators. |
| CruxMA236 | [49(8), p.401, MA236](https://cms.math.ca/wp-content/uploads/2023/10/Wholeissue_49_8.pdf#page=4); [solution 50(3), p.106](https://cms.math.ca/wp-content/uploads/2024/04/Wholeissue_50_3_2.pdf#page=7). Originally Indiana Collegiate Mathematics Competition 2006 P5. | Generalized from real multiplication to any semigroup: binary-closed S is partitioned into disjoint T,U, each closed under triple products; T or U is binary-closed. If x,y in T have xy∈U and z,w in U have zw∈T, associativity puts the same fourfold product in both classes. |
| CruxMA237 | [49(8), p.401, MA237](https://cms.math.ca/wp-content/uploads/2023/10/Wholeissue_49_8.pdf#page=4); [solution 50(3), p.106](https://cms.math.ca/wp-content/uploads/2024/04/Wholeissue_50_3_2.pdf#page=7). Originally University of Waterloo 1973 Junior Mathematics Contest P29. | 144 ordered integer triples satisfy |x||y||z|=12. Every solution has absolute coordinates from 1 through12, hence lies in the finite cube [-12,12]^3; kernel filter count and both directions of membership. |
| CruxMA242 | [49(9), p.462, MA242](https://cms.math.ca/wp-content/uploads/2023/11/Wholeissue_49_9_2.pdf#page=5); [solution 50(4), p.170](https://cms.math.ca/publications/crux/issue/?issue=4&volume=50). Earlier BC Junior/Senior High School Mathematics Contest 2000, senior final Part B P3. | (a) 25∣n!+1 iff n=4; factorial for n≥5 divisible by5, contradiction, remaining n checked. Includes also (b) 3∣x+2y implies 3∣y+2x by explicit witness. One source problem counted. |
| CruxMA249 | [49(10), p.516, MA249](https://cms.math.ca/wp-content/uploads/2024/01/Wholeissue_49_10-2.pdf#page=5); [solution 50(5), p.224](https://cms.math.ca/wp-content/uploads/2024/05/Wholeissue_50_5.pdf#page=10). Originally UKMT Senior Mathematical Challenge 2015 P24. | Largest length of a distinct-card row drawn from 1..25 with every adjacent gcd>1 is20. Any adjacent pair excludes 1,13,17,19,23 by bounded kernel check, induct over a chain with at least two cards, cardinality bound; an explicit 20-card path attains the bound. gcd>1 iff common prime factor. |

## Prior-statement screening (2026-12-26)

Baseline repository main commit `20ab066eb943d9f02041762ab735950d4c841fd0`
(382 modules). No current module with any accepted source identifier.
Screened pinned mathlib source (including Archive), miniF2F, ProofNet,
CompFiles, and complete combined Lean Workbook/Workbook Plus corpus
(140,214 natural/formal entries). Source-name, original contest-number,
and normalized mathematical-phrase searches included statements with
unfinished proofs. Independent reviewer repeated row-specific targeted
screening. The full-corpus targeted regex pass found zero pertinent
matches in all ten rows. One unrelated hit for MA225 (Workbook Plus7764,
hexagon side lengths, not labelings); local “smaller arc” phrase hits
were previous Euclid2025Q6a chord distances and CompFiles Imo2006P2
triangulation, not the eight-point statement.

Public web searches paired each MA number with “Crux Lean theorem GitHub”,
the original source identifiers listed above and terms “Lean theorem”,
“formalization”, “Lean proof”, plus exact mathematical phrases: consecutive
odd primes/three prime factors; TWENTY/CRICKET; smaller arc/three
points/eight points; hexagon AB CD EF labels; abc/cba/170; numerator
increased by1/fractions; ternary closure partition/2006 Indiana P5;
absolute product12/1973 Junior P29; factorial25/2000 BC P3; cards1–25
common prime factor/2015 SMC P24. Targeted indexed Trough/ATLAS and public
GitHub searches of these MA identifiers and phrases found source/ordinary
mathematical discussions or unrelated Lean content, not precise prior
Lean statements. Pith/Formal Papers were included in prior-art review
of publicly indexed Lean. This is a bounded search, not proof of global
novelty. Reused generic mathlib lemmas and proof tactics are not exact
predecessor statements.

## Verification

Lean 4.19.0, mathlib commit
`c44e0c8ee63ca166450922a373c7409c5d26b00b`.
Every accepted file individually compiled using
`lake env lean -DwarningAsError=true <absolute-file>`.
[Consolidated verification logs](VERIFICATION.txt) contain the actual `#print axioms` output. All main and
public auxiliary theorems rely only on subsets of standard Lean axioms
propext, Classical.choice and Quot.sound. No admitted claims,
native_decide, or extra axioms. Explicit finite checks use kernel
reduction. SHA256SUMS records the ten main source-file hashes.

MA239 was considered as an extra candidate, but only its confirmed local
printed typo was formalized. It is explicitly outside the ten main
modules; see [the independent correction](../Errata/Crux-2024-MA239.md) and dedicated Lean proof and audit log.

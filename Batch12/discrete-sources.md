# Batch 12 — ten discrete-mathematical propositions

Prepared 2026-12-26. Published educational journal problems from
*Crux Mathematicorum* (Canadian Mathematical Society, ISSN 1496-4309);
the mathematical statements here have been independently restated
and all Lean code is newly authored for this project. No claim of new
mathematics, worldwide formalization priority, or research publication
is made. Three earlier strictly verified reserves (MA101/176/182) were
never counted in the preceding batches; they are re-screened and
freshly recompiled for inclusion now.

| Module | Primary publication and earlier provenance | Exact result and verification method |
|---|---|---|
| CruxMA77 | [46(6), p.246, MA77](https://cms.math.ca/wp-content/uploads/2020/07/CRUXv46n6.pdf#page=4); [solution 47(1), p.8](https://cms.math.ca/wp-content/uploads/2021/02/CRUXv47n1-c.pdf#page=9). Originally Mathcon Finals 2018, Grade9 Part C Q32. | Probability that a uniform regular-decagon diagonal is neither shortest nor longest =4/7. Canonical increasing vertex-index pairs, separation 2..8 gives 35 diagonals; exclude separations 2,8 (shortest) and 5 (diameters, longest), leaving20. This is the exact discrete chord-class model; geometric criterion follows from strict increase of chord length with cyclic separation up to half-circle. Kernel counts and exact rational quotient. |
| CruxMA78 | [46(6), p.246, MA78](https://cms.math.ca/wp-content/uploads/2020/07/CRUXv46n6.pdf#page=4); [solution 47(1), pp.8–9](https://cms.math.ca/wp-content/uploads/2021/02/CRUXv47n1-c.pdf#page=9). Originally Mathcon Finals2018 Grade12 Part D Q43. | Unique three-digit natural n with actual decimal digit sum T(n)+3n=2020 is667. First prove algebraic digit uniqueness, then formally reconstruct actual mathlib Nat.digits using division and remainders, yielding the exact number-level iff. |
| CruxMA81 | [46(7), p.285, MA81](https://cms.math.ca/wp-content/uploads/2020/08/CRUXv46n7.pdf#page=4); [solution 47(2), p.74](https://cms.math.ca/wp-content/uploads/2021/03/CRUXv47n2.pdf#page=7). Modified 2018 Alberta High School Mathematics Competition P8. | Sum of positive integers below1260 divisible by neither2 nor3 equals264600. Exact finite range filter and kernel sum (zero excluded automatically by remainder tests). |
| CruxMA82 | [46(7), p.285, MA82](https://cms.math.ca/wp-content/uploads/2020/08/CRUXv46n7.pdf#page=4); [solution 47(2), pp.74–75](https://cms.math.ca/wp-content/uploads/2021/03/CRUXv47n2.pdf#page=8). Originally 2018 Alberta High School Mathematics Competition P12. | For aₙ=n²+2n+50, gcd(aₙ,aₙ₊₁)≤197 for all natural n (including zero); equality at n=97. Use integer polynomial combination 4aₙ−(2n+1)(aₙ₊₁−aₙ)=197, so gcd divides197; exact witness checked. |
| CruxMA83 | [46(7), p.285, MA83](https://cms.math.ca/wp-content/uploads/2020/08/CRUXv46n7.pdf#page=4); [solution 47(2), p.75](https://cms.math.ca/wp-content/uploads/2021/03/CRUXv47n2.pdf#page=8). Originally 2018 Alberta High School Mathematics Competition Part II P3. | For every natural n, actual decimal digit lengths of 26^n and 26^n+2^n equal. For n≥3, 26^n>10^(n+1), hence an intervening decimal threshold10^m would have m≥n+2. Divide the bounding inequalities by2^n, reducing to 13^n<4k≤13^n+1, impossible mod4. Use mathlib logarithm/digit-length characterization and explicit n=0,1,2 cases. |
| CruxMA85 | [46(7), p.285, MA85](https://cms.math.ca/wp-content/uploads/2020/08/CRUXv46n7.pdf#page=4); [editorial solution entry 47(2), p.76](https://cms.math.ca/wp-content/uploads/2021/03/CRUXv47n2.pdf#page=9). Originally 2018 Alberta High School Mathematics Competition Part II P4; official solution linked by journal. | Any multiset of items of weights3,4,5 totaling120 has a submultiset of weight60. Multiplicities a,b,c are arbitrary naturals with 3a+4b+5c=120. Form explicit finite list of 37 triples of total weight60; verify every candidate's weight, derive finite a≤40,b≤30 and c=(120−3a−4b)/5, certify some candidate fits componentwise for every feasible case in the kernel. Then obtain x≤a,y≤b,z≤c of weight60. Journal notes its submitted solutions were incomplete; no claim of novelty about ordinary mathematics. |
| CruxMA97 | [46(10), p.483–484, MA97](https://cms.math.ca/wp-content/uploads/2021/01/CRUXv46n10.pdf#page=4); [solution 47(5), pp.228–229](https://cms.math.ca/wp-content/uploads/2021/06/CRUXv47n5-b.pdf#page=11). Originally 36th W.J. Blundon Mathematics Contest (2019) P6. | Simultaneous exchange of one quarter of each rational inventory yields transformation (a,b)→(3a/4+b/4,3b/4+a/4). Difference halves, so initial difference16 becomes2 after three rounds. Exactly the published solution's rational simultaneous-transfer model, not a claim that three rounds of whole indivisible paintings are feasible. The editor at p.229 explicitly notes the half-paintings issue. |
| CruxMA101 | [47(1), p.4, MA101](https://cms.math.ca/wp-content/uploads/2021/02/CRUXv47n1-c.pdf#page=5); [solution 47(6), p.277](https://cms.math.ca/wp-content/uploads/2021/07/CRUXv47n6-b.pdf#page=7). Originally Australian Mathematics Competition 2014 Intermediate Q21. | Maximum visible dots in 3×3×3 stack of standard dice is153. Model maximal corner view by three visible exterior faces; at a die the three outward directional labels are distinct between1..6 and not opposite (sum7). For 0,1,2,3 visible faces local maxima are0,6,11,15, finite-cell sum153; explicit admissible orientation realizes it. Every smaller view sees a subset of these faces up to symmetry, as in source. Retained verified but uncounted in Batch11, fresh recheck here. |
| CruxMA176 | [48(6), p.312, MA176](https://cms.math.ca/wp-content/uploads/2022/06/Wholeissue_48_6.pdf#page=5), proposers Rikio Ichishima and Francesca Muntaner-Batle; [solution section 49(1), pp.8–11](https://cms.math.ca/publications/crux/issue/?issue=1&volume=49). | Decimal repunit of length2n, n>0, is never square. Recursive repunit, residue3 mod4 for every length≥2; squares have residue0 or1 by bounded modular reasoning. Ordinary prior texts contain stronger all-length≥2 result; no matching or stronger public Lean declaration located in bounded re-screen. Previously uncounted reserve (Batch09/10). |
| CruxMA182 | [48(7), pp.372–373, MA182](https://cms.math.ca/wp-content/uploads/2022/09/Wholeissue_48_7.pdf#page=7); [solution 49(2), p.65](https://cms.math.ca/wp-content/uploads/2023/03/Wholeissue_49_2.pdf#page=7). Originally PRISM (Problem Solving for Irish Second-level Mathematicians) 2015 Q20. | Triplets A always truthful, D always lies, T unrestricted. Late triplet claims to be T; two other distinct triplets make claims that late one was A and D respectively. Formal finite case split establishes the late triplet is Dara; explicit consistent assignment. Previously uncounted reserve (Batch09/10). |

## Prior-statement screen, 2026-12-26

Baseline 622 main Lean modules, local restored worktree
lean-math-proofs-batch12 (the underlying historical Git HEAD may remain
bf04d78 until the parent applies later verified source overlays; review
used the actual complete 622-module worktree). None of these ten accepted
source identifiers was already published in the baseline.
Pinned mathlib including Archive, miniF2F, ProofNet, CompFiles and
canonical full Workbook/Workbook Plus 140,214 entries were targeted
by natural-language and formal-equation fingerprints. Full-corpus regex
pass returned zero precise hits across all ten: regular decagon
diagonal lengths; T(n)+3n=2020; 1260 nonmultiples2/3; consecutive
gcd of n²+2n+50; 26^n and26^n+2^n equal digit length; 120kg to60kg
with weights3,4,5; three simultaneous quarter exchanges and16/2;
27 dice dots153; non-square even repunits; Antonia/Dara/Tosia.
Independent reviewer performed parallel source and canonical searches.
Public indexed searches paired source IDs and alternate contest IDs
listed above with Lean/theorem/formalization/GitHub, exact formulas,
and Trough/ATLAS, Pith/Formal Papers. Prior reserve checks were repeated,
including all-length repunit square impossibility. Ordinary source,
tutorial and textbook proof matches only; no known precise Lean
declaration (including unfinished ones) or stronger covering Lean
result located in bounded searches. Not a worldwide originality claim.

## Strict verification

Lean 4.19.0, mathlib c44e0c8ee63ca166450922a373c7409c5d26b00b.
All accepted files freshly compiled individually with
`lake env lean -DwarningAsError=true <absolute-file>`. Successful
logs contain actual `#print axioms` audit output, only standard
propext, Classical.choice and Quot.sound or subsets. Finite calculations
use the kernel. No admit/sorry, native_decide, or custom global axioms.
SHA256SUMS contains ten main source hashes. Debugging logs excluded from
accepted files.

### Additional independent source correction (not counted)

MA96(b), confirmed published radius formula omitted absolute value
for the allowed negative ordinates, and accidentally allows coincident
points with nonunique circle. See errata/ERRATA.md and independently
strict-checked CruxMA96Radius.lean/.log; visual PDF page confirmed.
The local corrected equations and counterexamples are verified.
This additional file is outside the ten main modules.

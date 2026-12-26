# Batch07 — number theory and algebra contest proofs

Ten new British Mathematical Olympiad formalizations. Search date 2026-12-26. No exact publicly located Lean statement (including unproved premises and wanted statements) after bounded searches; not a claim of worldwide first formalization. Source statements below are mathematical restatements, not extended reproduction.

| File | Primary source | Complete mathematical target and proof strategy |
|---|---|---|
| BMO2010R1Q2 | [2010 Dec 2, BMO Round 1 Q2](https://bmos.ukmt.org.uk/home/bmo1-2011.pdf#page=1) | Integer side s>6, positive integer tunnel side x<6; remaining cube volume s³−sx² equals complete surface area 6s²−2x²+4sx iff a witness exists for x=5. Bound s≤10, case analysis, witness s=10. |
| BMO2011R1Q1 | [2011 Dec 2, BMO Round 1 Q1](https://bmos.ukmt.org.uk/home/bmo1-2012.pdf#page=1) | Classify integer n for which n²+20n+11 is an integer square: n=35 or −55. Difference of squares equals 89, bound factors and check all divisors. |
| BMO2011R1Q4 | [2011 Dec 2, BMO Round 1 Q4](https://bmos.ukmt.org.uk/home/bmo1-2012.pdf#page=1) | Two positive bag counts may be reduced by removing equal counts or doubling one bag. Always emptyable. Replacing doubling by tripling makes universal emptyability false. Inductive finite-reachability relation; decreasing difference for constructive doubling, parity invariant for tripling. |
| BMO2012R1Q4 | [2012 Nov 30, BMO Round 1 Q4](https://bmos.ukmt.org.uk/home/bmo1-2013.pdf#page=1) | Positive n with both 12n−119 and 75n−539 squares iff n=12 or20. Taking absolute roots, factor difference of squares to 819, enumerate all positive bounded divisors by kernel decision, use root-integrality and original equation. |
| BMO2013R1Q3 | [2013 Nov 29, BMO Round 1 Q3](https://bmos.ukmt.org.uk/home/bmo1-2014.pdf#page=1) | Highest power of 3 dividing the integer consisting of 3^2013 decimal digits all equal to 3 is 3^2014. Define exact decimal recursion; prove for all k that 3^(k+1) divides but 3^(k+2) does not divide the 3^k-digit repdigit, via cubing and factorization preserving nonzero residue. Final theorem specializes k=2013 without computing astronomical values. |
| BMO2015R1Q1 | [2015 Nov 27, BMO Round 1 Q1](https://bmos.ukmt.org.uk/home/bmo1-2016.pdf#page=1) | During Jan 1 2015–Dec 31 2016 inclusive, day d=0,…,730 has d+1 books and floor(d/14)+1 shelves. Exactly 89 days permit equal full shelf counts. Use finite kernel evaluation of precise divisibility condition on all 731 days, counting the leap year. |
| BMO2015R1Q3 | [2015 Nov 27, BMO Round 1 Q3](https://bmos.ukmt.org.uk/home/bmo1-2016.pdf#page=1) | Greatest possible number of consecutive terms of a real quadratic A n²+B n+C (A≠0) also consecutively matching Fibonacci numbers is 4. Show any 5 consecutive matches imply two vanishing third differences, incompatible with positive Fibonacci term. Witness A=B=1/2,C=2 at n=0 vs Fibonacci m=3. |
| BMO2016R1Q2 | [2016 Dec 2, BMO Round 1 Q2](https://bmos.ukmt.org.uk/home/bmo1-2017.pdf#page=1) | For y>0 and bracket x=max(x,1/x), equation 5y bracket(8y) bracket(25y)=1 iff y=1/40 or8/125. Split by reciprocal maxima, algebraic simplification and exclude both-max branch. |
| BMO2016R1Q3 | [2016 Dec 2, BMO Round 1 Q3](https://bmos.ukmt.org.uk/home/bmo1-2017.pdf#page=1) | Positive integer pairs satisfying n²−6n=m²+m−10 iff m=1 and n=2 or4. Complete squares; positive factors of5, bounded case split. |
| BMO2017R1Q1 | [2017 Dec 1, BMO Round 1 Q1](https://bmos.ukmt.org.uk/home/bmo1-2018.pdf#page=1) | Compare sums of remainders on dividing 365 by every integer 1..365 vs 366 by every integer 1..366. First sum larger by13. Exact finite-sum calculation in kernel. |

## Public searches
Queries searched competition date and formula/characteristic wording with Lean and Github:
- "British Mathematical Olympiad" "2016" "5y" "25y" Lean GitHub formalization
- "British Mathematical Olympiad" "n^2" "6n" "m^2" "10" 2016 Lean GitHub
- "British Mathematical Olympiad" "successive terms" "Fibonacci" 2015 Lean formalization
- "British Mathematical Olympiad" "2013" "digit 3s" "highest power" Lean
- "British Mathematical Olympiad" "12n" "119" "75n" "539" Lean GitHub
- "British Mathematical Olympiad" "2011" "20n" "11" square Lean formalization
- "British Mathematical Olympiad" "2011" "Triple the number of balls" Lean GitHub
- "British Mathematical Olympiad" "2010" "square hole" "surface area" Lean GitHub
- "British Mathematical Olympiad" "365" "366" "remainders" Lean GitHub
- "British Mathematical Olympiad" "2015" "book" "shelf" "2016" Lean GitHub
- site:trough.jackmccarthy.org/roadmap/atlas "British Mathematical Olympiad"
- site:github.com/facebookresearch/atlas-lean ("BMO" OR "British Mathematical Olympiad")
- site:pith.science "British Mathematical Olympiad" Lean
- "British Mathematical Olympiad" "Formal Papers" Lean

Returned official papers, reports and informal solutions/reprints; no exact Lean statement or proof for accepted target found. BMO2013R1Q3's exponent-lifting *general theorem* is already formalized in Mathlib, but this decimal-repdigit contest target was not located; an independently proved elementary specialization is supplied.

## Local exact screening
Full canonical Workbook + Plus natural and formal statements (140214 rows, dataset revision 4db66c03298bb5a20b5b1e1923d8f42051a4851f), Mathlib (c44e0c8ee63ca166450922a373c7409c5d26b00b), miniF2F (5746b7d), ProofNet (509ad79), Compfiles (3bea83d), and the 322-module baseline main 7da710f. [Normalized fingerprint script](number-screen.py) and [record IDs/counts](number-screen-counts.txt) are included. The public reproduction script accepts the pinned corpus directory (lean_workbook.json, miniF2F, ProofNet, compfiles), Mathlib root and historical repository root. Source excerpts are deliberately omitted. Independent reviewer conducted separate targeted full-corpus search; no precise hits for accepted ten. Exclusions, not counted:
- BMO2012R1Q3 exact source and declaration Lean Workbook Plus 75008 (raw 132329).
- BMO2010R1Q1 same original target in natural solution Lean Workbook Plus 3621 (raw 60942), imperfect formalization; conservatively excluded.
- BMO2014R1Q2 exact statement Lean Workbook Plus 72449 (raw 129770).
- BMO2014R1Q4 already has main integrality component in Workbook 32441 and Plus 53375, 9936; excluded rather than narrower divisibility novelty.
- Other screened backup candidates not selected, not counted.

## Verification
Every selected file independently compiled with pinned Lean 4.19 + Mathlib using `lake env lean -DwarningAsError=true`. Logs show `#print axioms` uses only permitted standard axioms, no sorry/native_decide/custom global axiom. Consolidated verification and SHA256 in VERIFICATION.txt. No confirmed original source error in this tranche.

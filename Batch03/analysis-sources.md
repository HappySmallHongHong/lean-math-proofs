# Batch 03: ten journal results in analysis and algebra

All variables in these propositions are real unless otherwise noted. Exact fully quantified statements are in the ten Lean source files. `cyc` means sum over the three cyclic permutations and `S=a+b+c`. All are distinct from the previous 81 modules; familiar general library tools (arithmetic identities, Jensen, monotonicity via derivatives) are not counted as new theorems.

| Module | Primary source and original statement | Main proof |
|---|---|---|
| AndoCubic | T. Ando (2011), reproduced in Shi–Wu, *Simple proofs of three homogeneous cyclic inequalities of three variables of degree three and four*, Acta Math. Acad. Paedagog. Nyíregyháziensis 28 (2012), 21–24, Thm 1.1, Eq (1.1). For x,y,z≥0 and t∈ℝ, t² cyc x³+(t⁴−2t) cyc x²y ≥ (2t³−1) cyc xy²+(3t⁴−6t³+3t²−6t+3)xyz. Equality iff x=y=z or the cyclic ratios t:0:1 (encoded without division). | Rotate minimum to x; write y=x+u,z=x+v; exact gap x(t²−t+1)²(u²−uv+v²)+(tu−v)²(t²v+u). Check zeros including t=0, cyclic permutations. |
| ShiWuDegreeSeven | Same paper, **Lemma 1, Eq (3.2)**. For x,y,z≥0, cyc x⁷ − cyc (y+z)x⁶ − cyc (y²+z²)x⁵ + cyc (y³+z³)x⁴ + cyc yz(y+z)x⁴ + xyz cyc x⁴ − xyz cyc y²z² − x²y²z² cyc x ≥ 0. | Symmetry; sort variables and set y=x+a, z=x+a+b. Polynomial identity with all nonnegative terms. |
| ChesneauTwoParameter4 | C. Chesneau, *A collection of six two-parameter families of cyclic inequalities*, JCSAM 8(2) (2026), 239–248, **Thm 2.4 p.244**. For a,b,c>0, k,l≥0: cyc (a³+2a²b+ab²(2−l)−b³l)/(a²+(2+k)b(a+b)) ≥ (2−l)S/(2+k). | Nonnegative square gap term vs a−(ka+lb)/(k+2); sum. Distinct denominator and numerator from Batch02 Thm 2.3. |
| ChesneauTituSupplement | C. Chesneau, *Three one-parameter families of cyclic inequalities proved by the Titu lemma*, JCSAM 8(2) (2026), 217–223, Thm 3.1, p.222. a,b,c>0: cyc a²/(ab+3bc+2ca)≥1/2. | Quadratic tangent gap, followed by ab+bc+ca≤(a+b+c)²/3. |
| ChesneauNesbittExponential | C. Chesneau, *Two inequalities derived from the Nesbitt inequality*, JCSAM 8(2) (2026), 201–205, Thm 2.1 p.202. For b,c>0 and x≥0, (1+x/c)^b(1+x/b)^c≥exp(3x/2−x²/(2(b+c))). | Derivative nonnegativity on [0,∞) via algebraic Nesbitt bound; logarithm and real-power identities. |
| ChesneauNesbittArctan | Same article, Thm 2.2 p.203. For b,c>0 and x≥0, (b/√c) arctan(x/√c)+(c/√b) arctan(x/√b)≥3x/2−x³/(3(b+c)). | Derivative nonnegativity on [0,∞), applied to Nesbitt with first argument x²; verified arctangent chain rule and square-root identities. |
| ChesneauConvexCyclic | C. Chesneau, *On an Inequality Analogous to the Nesbitt Inequality*, Earthline J. Math. Sci. 16(6) (2026), 1035–1045, Thm 2.1 p.1036. For any convex f:(0,∞)→ℝ and a,b,c>0, af(a+2b)+bf(b+2c)+cf(c+2a)≥Sf(S). Equality holds when a=b=c (not claimed iff). | Jensen with weights a/S,b/S,c/S and exact cyclic weighted mean S. |
| ChesneauConvexComposition | Same article Thm 4.1 p.1040. For f convex on (0,∞), g convex and monotone increasing on ℝ, a,b,c>0: cyc g(af(a+2b))≥3g(Sf(S)/3); equality when a=b=c. | Weighted Jensen on f, unweighted Jensen on g and monotonicity, plus direct equality identity. |
| ChesneauConvexAdjacent | Same article Thm 4.2 p.1042. For f convex on (0,∞), g convex and monotone increasing on ℝ, a,b,c>0: cyc g(af(a+2b)+bf(b+2c))≥3g(2Sf(S)/3); equality when a=b=c. | Jensen on three adjacent sums; their arithmetic mean is twice the previous mean. Direct equality identity. |
| MarghidanuPowerMonotonicity | Dorin Mărghidanu, *Extensions and refinements for Nesbitt and Cîrtoaje inequalities*, Romanian Mathematical Magazine, 2023-10-06, Prop.1. For a,b,c>0 and 0≤s≤t, cyc a^s/(b^s+c^s)≤cyc a^t/(b^t+c^t). | Decompose power-sum gap into three products of same-sign factors; order preservation for nonnegative real powers. The real exponent domain includes zero. |

## Primary references

- Ando original: https://ajmaa.org/searchroot/files/pdf/v7n2/v7i2p11.pdf ; Shi–Wu PDF https://epa.oszk.hu/05400/05408/00029/pdf/EPA05408_AMAPN_2012_1_21-24.pdf#page=1 ; journal page https://emis.muni.cz/journals/AMAPN/vol28_1/3.html
- https://doi.org/10.37418/jcsam.8.2.8 ; https://www.research-publication.com/jcsam/uploads/papers/vol-08/iss-02/JCSAM-2026-N02-08.pdf
- https://doi.org/10.37418/jcsam.8.2.5 ; https://www.research-publication.com/jcsam/uploads/papers/vol-08/iss-02/JCSAM-2026-N02-05.pdf
- https://doi.org/10.37418/jcsam.8.2.2 ; https://www.research-publication.com/jcsam/uploads/papers/vol-08/iss-02/JCSAM-2026-N02-02.pdf
- https://doi.org/10.34198/ejms.16626.66.10351045 ; https://earthlinepublishers.com/index.php/ejms/article/download/1258/772
- Romanian Mathematical Magazine archive https://www.ssmrmh.ro/2023/10/ ; article PDF https://www.ssmrmh.ro/wp-content/uploads/2023/10/EXTENSIONS-AND-REFINEMENTS-FOR-NESBITT-AND-C%C3%8ERTOAJES-INEQUALITIES.pdf#page=3

## Bounded novelty search, 2026-12-26

Web/GitHub-indexed queries: each DOI 10.37418/jcsam.8.2.2, .5, .8 and 10.34198/ejms.16626.66.10351045 plus Lean/formalization/GitHub; “Marghidanu” “Nesbitt” Lean formalization GitHub; “Nesbitt” “monotonically increasing” Lean rpow GitHub formalization; “Ando” “Shi” “Wu” cubic degree seven inequality Lean GitHub formalization. Returned source papers and related research, but no matching Lean formalization. Local name/title and DOI grep over mathlib Mathlib & Archive and downloaded public miniF2F and ProofNet sources returned zero matches for these papers; the downloaded 25,214-row Lean-Workbook corpus was also searched using author/title/DOI and literal distinctive formula strings, giving zero hits for all 15 patterns (including whitespace-stripped t^4-2*t, 3*t^4-6*t^3, a*f(a+2*b), 3*b*c+2*c*a, both exp/arctan bound exponents, a^s/(b^s+c^s), and the Thm 2.4 numerator fragment). The existing algebraic/formal methods are known, but **no prior exact Lean statement/proof was located in the bounded searches**. Private/unindexed/semantically rephrased material may exist; no global-first claim.

## Reproduction

`lake env lean -DwarningAsError=true /path/to/source.lean` for each source file under Lean 4.19.0, pinned mathlib c44e0c8ee63ca166450922a373c7409c5d26b00b. No sorry, admit, native_decide, or custom global axioms. Actual strict checksums, outputs, and exit statuses in VERIFICATION.txt.

Root full-corpus screening: [analysis-full-workbook.txt](analysis-full-workbook.txt) records the 140,214-entry lexical scan and reviewed candidate hits.

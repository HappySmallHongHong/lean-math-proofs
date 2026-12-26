# Analysis and algebra: ten independently formalized journal results

**Verification and bounded novelty screening:** 2026-12-26. Lean 4.19.0 / mathlib commit c44e0c8ee63ca166450922a373c7409c5d26b00b. Each file contains an independent proof of a complete universally quantified statement with the original assumptions, not a special case or a renamed imported theorem. The Ando/ Shi–Wu item includes its equality condition and the all-real extension noted in the source. See the corresponding Lean file for the exact fully expanded cyclic sum. Nine published theorem families/conclusions and one explicitly published conjecture are counted here, all as mathematical propositions, not competition problems.

## Sources and exact propositions

Notation: `cyc F(a,b,c) = F(a,b,c)+F(b,c,a)+F(c,a,b)`; `S=a+b+c`; `Q=a²+b²+c²`.

### A. Christophe Chesneau, *On three one-parameter families of cyclic inequalities*, JCSAM 8(2) (2026), 207–212.
DOI: https://doi.org/10.37418/jcsam.8.2.3
Publisher PDF: https://www.research-publication.com/jcsam/uploads/papers/vol-08/iss-02/JCSAM-2026-N02-03.pdf
Author-posted full text: https://www.researchgate.net/publication/410259856_ON_THREE_ONE-PARAMETER_FAMILIES_OF_CYCLIC_INEQUALITIES
Bibliography: https://www.izvor.net.mk/article.php?id=383767

All variables are real; a,b,c>0 and t>−2, as in the source (t denotes θ).

| File and source | Exact inequality |
|---|---|
| ChesneauOneParameter1.lean, Thm 2.1 p.208 | cyc [a²(a+bt−b)/(a²+abt+b²)] ≥ tS/(t+2) |
| ChesneauOneParameter2.lean, Thm 2.2 p.209 | cyc [(a³+a²bt+a²b+ab²t−b³)/(a²+abt+2ab+b²t+2b²)] ≥ tS/(t+2) |
| ChesneauOneParameter3.lean, Thm 2.3 p.210 | cyc [a²(at+a+bt)/(a²t+2a²+abt+2ab+b²)] ≥ tS/(t+2) |
| ChesneauPublishedConjecture.lean, unnumbered conjecture p.211 | cyc [(a³+a²bt+ab²t+ab²+b³)/(a²+abt+b²)] ≥ (2t+3)S/(t+2) |

Proof idea for the three theorems: subtract the local lower bound a−(a+b)/(t+2), then use each explicit nonnegative square gap and positivity of the appropriate denominator. Sum cyclically.

**Published conjecture:** The final paragraph of the journal article explicitly labels this a conjecture. The source hypotheses and every term were checked against the author-posted full text. Let D=a²+tab+b²=(a−b)²+(t+2)ab>0. Then the numerator N equals (a+b)D−a²b, so

    N/D − (a+b−a/(t+2)) = a(a−b)²/((t+2)D) ≥ 0.

Summing cyclically gives precisely (2t+3)S/(t+2). This elementary proof was derived independently during this project and is fully checked by Lean; it establishes the stated conjecture, but we make **no claim of being the first people to prove it**, and do not assert the conjecture remains open elsewhere.

### B. Christophe Chesneau, *Three one-parameter families of cyclic inequalities proved by the Titu lemma*, JCSAM 8(2) (2026), 217–223.
DOI: https://doi.org/10.37418/jcsam.8.2.5
Publisher PDF: https://www.research-publication.com/jcsam/uploads/papers/vol-08/iss-02/JCSAM-2026-N02-05.pdf

All variables real, a,b,c,k>0.

| File and source | Exact inequality |
|---|---|
| ChesneauTitu1.lean, Thm 2.1 p.218 | cyc [a³/(b+kc)] ≥ Q/(k+1) |
| ChesneauTitu2.lean, Thm 2.2 p.219 | cyc [a⁴/(a²+kab+b²)] ≥ Q/(k+2) |
| ChesneauTitu3.lean, Thm 2.3 p.221 | cyc [a⁴/(a²+k(ab+bc))] ≥ Q/(2k+1) |

Proof idea: use exact squared gaps corresponding to X²/Y ≥ 2X/C−Y/C² with Y,C>0. For the first case X=a², Y=a(b+kc), C=k+1; for the second and third cases X=a² with Y the displayed denominator and C=k+2 or 2k+1. Sum and bound ab+bc+ca≤Q via squares. No invocation of a completed formalization of the same conclusion.

### C. Christophe Chesneau, *A collection of six two-parameter families of cyclic inequalities*, JCSAM 8(2) (2026), 239–248.
DOI: https://doi.org/10.37418/jcsam.8.2.8
Publisher PDF: https://www.research-publication.com/jcsam/uploads/papers/vol-08/iss-02/JCSAM-2026-N02-08.pdf

All variables real, a,b,c>0, k,l≥0.

| File and source | Exact inequality |
|---|---|
| ChesneauTwoParameter1.lean, Thm 2.1 | cyc [a(a²+(1−l)b²)/(a²+kab+b²)] ≥ (2−l)S/(2+k) |
| ChesneauTwoParameter3.lean, Thm 2.3 | cyc [a(2a²+ab(2−l)+b²(1−l))/((2+k)a(a+b)+b²)] ≥ (2−l)S/(2+k) |

Proof idea: subtract a−(ka+lb)/(k+2), factor the local gap as (ka+lb)q²/((k+2)D) with D the positive displayed denominator, and q=a−b or b respectively. Sum.

### D. Tetsuya Ando (2010), as reproduced by Shi-Chang Shi and Yu-Dong Wu, *Simple proofs of three homogeneous cyclic inequalities*, Acta Math. Acad. Paedagog. Nyiregyhaziensis 28 (2012), 21–24.
Publisher/archive PDF: https://epa.oszk.hu/05400/05408/00029/pdf/EPA05408_AMAPN_2012_1_21-24.pdf
AndoShiWuQuartic.lean: theorem 1.2(1), equation (1.2) and Remark 1's all-real extension.

For all real x,y,z,t, define

    L = x⁴+y⁴+z⁴ + (t²+8)/4 (x²y²+y²z²+z²x²) + t(t−2)/2 (x+y+z)xyz
    R = t[xy(x²+y²)+yz(y²+z²)+zx(z²+x²)].

Then R≤L, with equality iff 2(x²+y²+z²)=t(xy+yz+zx). Proof: L−R = [2(x²+y²+z²)−t(xy+yz+zx)]²/4; the identity, nonnegativity and equality equivalence are verified in Lean. The all-real statement is stronger than restricting the variables to nonnegative reals.

## Prior formalization screen (bounded)

The relevant public results were searched under the following queries on 2026-12-26:

- Each DOI 10.37418/jcsam.8.2.3, .5, .8 with '"Lean" formalization' and 'site:github.com "Chesneau" [DOI] Lean'.
- '"Chesneau" "cyclic inequalities" Lean formal proof mathlib Chebyshev'; '"Chesneau" "cyclic inequalities" Lean 4 theorem proof'; '"Chesneau" "cyclic inequalities" site:github.com/google-deepmind/formal-papers'; 'site:github.com/google-deepmind/formal-papers "Chesneau"'; 'site:github.com/leanprover-community/mathlib4 "Chesneau"'.
- For the conjecture separately: '"10.37418/jcsam.8.2.3" Lean conjecture formal proof'; '"2θ + 3" "Chesneau" inequality conjecture Lean'. Returned source article and related research, no matching proof.
- '"Simple proofs of three homogeneous cyclic" Lean formalization Shi Wu Ando quartic'; 'site:github.com "Ando" "Shi" "Wu" "homogeneous cyclic inequalities" Lean'; '"Ando" "homogeneous cyclic inequalities" Lean mathlib formalized'.
- Compfiles catalog homepage https://dwrensha.github.io/compfiles/: no match for Chesneau or Ando. This homepage check is **not** claimed to be a complete search of every linked file.
- Local pinned mathlib Mathlib and Archive source trees: case-insensitive grep for Chesneau, jcsam.8.2.[358], AndoShiWu, Shi-Chang Shi, Yu-Dong Wu, and article title fragments; formula search for e.g. 'a ^ 4 / (a ^ 2', 'a ^ 3 / (b +', '(2 * t + 3) / (t + 2)', 'a ^ 2 * (a + b * t'. No matches.
- Local downloaded miniF2F and ProofNet public source trees: no match by Chesneau, JCSAM, Ando-Shi-Wu and title fragments. Also checked all 25,214 rows of downloaded Lean-Workbook parquet (natural_language_statement and formal_statement, searching text and whitespace-stripped text). No matches for Chesneau, JCSAM, Ando-Shi-Wu, targeted titles or formula fragments 'a^4/(a^2+k*a*b+b^2)', 'a^3/(b+k*c)', 'a^4/(a^2+k*(a*b+b*c))', '(2*t+3)/(t+2)', 'a^2*(a+b*t-b)', '(2-l)/(2+k)', 't*(t-2)/2'. This is literal-pattern screening, not proof of semantic absence.
- A genuine related result found and excluded: https://github.com/M3RCU3Y/damascus-inequality-nestedness concerns another Chesneau article (DOI 10.1007/s11139-026-01345-1), not any statement herein.

Result: **no exact prior Lean formalization located within these sources and search terms**. The screen is bounded; unindexed, private, differently phrased or later public material could exist. Established basic mathematical lemmas and mathematical proof methods are not claimed as new.

## Reproduction

From the pinned mathlib checkout with Lean 4.19.0 on PATH, run for every file individually:

    lake env lean -DwarningAsError=true /path/to/file.lean

All 10 commands exited 0 with warnings made errors and with the final theorem reporting only standard Lean axioms `[propext, Classical.choice, Quot.sound]`. No proof uses sorry, admit, custom axioms, or native_decide. See VERIFICATION.txt for actual commands' results and SHA256 fingerprints.

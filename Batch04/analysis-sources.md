# Batch 04: ten journal mathematical propositions (analysis and algebra)

Source check and bounded prior-art screen: 2026-12-26. Exact quantified statements in each Lean file; all variables real unless noted. The three Chesneau gap propositions are counted specifically as independent published **exact identities for the difference between both sides**, not as new proofs of their already-public underlying lower bounds.

| Module | Original source and statement | Proof |
|---|---|---|
| XuShaferFinkLemma3 | S.-W. Xu, J.-L. Sun, C.-P. Chen, *New Shafer-Fink type inequalities for inverse trigonometric, inverse hyperbolic and arc lemniscate functions*, 2026, Lemma 3, (15)–(17). For 0<x<√15/4: 1/√(225−240x²)>1/15+(8/225)x²+(32/1125)x⁴+(256/10125)x⁶+(3584/151875)x⁸; 17920x⁸−97120x⁶+159000x⁴−103500x²+23625>0; √(225−240x²)>15(15−16x²)/(15−8x²). | Establish denominators and nonnegative square comparisons; quartic t=x² positive on five rational subintervals via explicit homogeneous polynomial certificates. |
| XuShaferFinkLemma4 | Same paper Lemma 4. G(t)=5t⁴³−218t³⁰+720t¹⁷−455t¹³−52; G(t)<0 for 0≤t<1 and G(1)=0. **Corrected source typo:** the original text says “negative on [0,1] and G(1)=0,” logically inconsistent at t=1. Formal statement uses [0,1) plus explicitly proved endpoint. | Factor (t−1)²; bound positive coefficients by sum 455 and powers by monotonicity, giving negative remaining factor. |
| ChesneauGapInverseCube | C. Chesneau, *On the Generalized Gap Identity for the Bergström Inequality*, Earthline J. Math. Sci. 16(6) (2026), 1215–1244, Prop. 3.3 pp.1223–1225. For a,b,c>0, cyc 1/[a³(b+c)]−(ab+bc+ac)/(2a²b²c²)=(ab+bc+ac)/2·cyc (a−b)²/[a³b³(b+c)(c+a)], nonnegative gap with equality iff a=b=c. | Clear positive denominators and prove rational identity by ring; nonnegative gap terms and iff. |
| ChesneauGapWeightedCycle | Same paper Prop. 3.4 p.1226. For a,b,c>0, cyc a/(2a+b+3c)−1/2=1/[2(a+b+c)²]·cyc ab(a+b−2c)²/[(2a+b+3c)(2b+c+3a)], nonnegative gap and equality iff a=b=c. | Exact rational identity; all squared terms vanish iff the three linear equations imply equality. |
| ChesneauGapQuadraticCycle | Same paper Prop. 3.7 p.1232. For a,b,c>0, cyc a²/(a²+2bc)−1=1/(a+b+c)²·cyc (a−b)²(2ac+2bc−ab)²/[(a²+2bc)(b²+2ca)], nonnegative gap and equality iff a=b=c. | Rational identity; each factor is nonnegative, and assuming any unequal pair forces contradictory positive-variable quadratic equalities. |
| BatinetuSitaruAnastaseProduct | Bătinetu-Giurgiu, Daniel Sitaru, Florică Anastase, *Ji Chen's inequality revisited form*, Romanian Mathematical Magazine (2022), Eq. (5). For m,n,p,x,y,z>0, (x²y²+p²)(y²z²+m²)(z²x²+n²)≥¾(mnxy+npyz+pmzx)². | Independent elementary sum-of-squares proof of Alt's base estimate, substitute xy/p, yz/m, zx/n and multiply by positive scaling factor (mnp)². |
| KyriakisLogArctan | A. Kyriakis, *A collection of inequalities involving log function*, EJMAA 13(2) (2025), Theorem **2.8**, Eq. (8). For x≥0, 2x(x−arctan x)≤x²log(1+x²). | Derivative of x log(1+x²)−2x+2 arctan x is log(1+x²)≥0; baseline zero plus nonnegative multiplication. |
| MarghidanuMeanMonotone | Dorin Mărghidanu, *On some means that refine AM-PM inequality*, Romanian Mathematical Magazine (2024), Proposition 4. For a,b≥0, M(x)=(√(a²x+b²(1−x))+√(b²x+a²(1−x)))/2 is continuous on [0,1], monotone on [0,1/2], antitone on [1/2,1]. | Direct square comparison rather than derivative division; includes a=b=0 and all endpoints. |
| MarghidanuCyclicPowerMean | Same paper Theorem 7, Eq. (15): n≥1, m≥2 integers, a_i,p_i≥0, Σp_i=1; for cyclic i+j modulo n, (Σa_i)/n ≤ (Σ_i(Σ_j p_j a_{i+j}^m)^(1/m))/n ≤ ((Σa_i^m)/n)^(1/m). Full arbitrary n,m, not fixed-dimensional specialization. | Concavity of rpow exponent 1/m, weighted Jensen and uniform Jensen, exact cyclic permutation of finite sums. |
| RenTwoWeightLogConvex | Ren, Ighachane, Huy, Benchiheb, *A new class of log-convexity inequalities and applications*, J. Inequal. Appl. 2026:64, Theorem 2.3 (i)–(ii). Positive f with log f convex on [0,1]; if 0<x≤y≤1/2, x^(x/y)f(x)+x²/y·[yf(1)+(1−y)f(0)−f(y)]≤x²f(1)+(1−x)²f(0). Reflected case 1/2<x≤y≤1: (1−y)^((1−y)/(1−x))f(y)+(1−y)²/(1−x)·[xf(1)+(1−x)f(0)−f(x)]≤y²f(1)+(1−y)²f(0). For y=1 and x<1, direct evaluation under 0^0=1 yields equality. At x=y=1 the ordinary source expression is undefined (0/0), so the Lean statement uses its totalized rpow and division conventions and proves equality; no joint continuous extension is asserted. | Exact log convexity via exp/log, weighted AM–GM, nonnegative correction, affine reflection and separately checked endpoint. |

Here `cyc` denotes cyclic sum.

## Primary source links

- Xu/Sun/Chen (2026): https://doiserbia.nb.rs/img/doi/1452-8630/2026%20OnLine-First/1452-86302600010X.pdf#page=2
- Chesneau (2026): https://www.earthlinepublishers.com/index.php/ejms/article/download/1282/791/#page=5
- Bătinetu-Giurgiu/Sitaru/Anastase (2022): https://www.ssmrmh.ro/wp-content/uploads/2022/04/JI-CHENS-INEQUALITY-REVISITED-FORM.pdf#page=1
- Kyriakis (2025): https://journals.ekb.eg/article_453268_174a308bb8afa124c0d9e27a85e7130a.pdf#page=3
- Mărghidanu (2024): https://www.ssmrmh.ro/wp-content/uploads/2024/06/ON-SOME-MEANS-THAT-REFINE-AM-PM-INEQUALITY.pdf#page=3
- Ren et al. (2026): https://doi.org/10.1186/s13660-026-03473-0 ; https://link.springer.com/article/10.1186/s13660-026-03473-0

## Bounded prior-art screen

Web searches by paper name/author/DOI combined with Lean, GitHub, formalization, ATLAS and Trough; source and related results found, no exact full new paper statements/proofs located. Public benchmark literal screen of all **140,214** canonical Lean Workbook / Workbook Plus rows (both natural language and formal statements, whitespace-normalized) included author names, distinctive constants and formulas for each new target. For example 17920*x^8−97120*x^6, 225−240*x^2, 5*t^43−218*t^30, 720*t^17−455*t^13, 2*x*(x−Real.arctan x), (a−b)^2*(2*a*c+2*b*c−a*b)^2, (a−b)^2/(a^3*b^3, m*n*x*y+n*p*y*z+p*m*z*x, x^2*y^2+p^2, a^2*x+b^2*(1−x), x^(x/y)*f x, x^2/y*(y*f1 yielded zero hits. Four hits for ab(a+b−2c)^2 (indices 4834, 49946, 89259, 108232) refer to an unrelated strengthened AM–GM expression (a+b+c)^3−27abc≥4ab(a+b−2c)^2/(a+b), not the new gap.

**Explicit known/related statements, not counted as new:**
- ChesneauGapWeightedCycle: underlying bound 1/2≤Σ a/(2a+b+3c) already appears in Lean Workbook `lean_workbook_7721` (combined index 7721) and Workbook Plus `lean_workbook_plus_32995` (index 90316), same positivity assumptions. Both are public pending/placeholder statements; the complete original published equality-of-gap equation and iff are separate stronger target, **not** located.
- ChesneauGapQuadraticCycle: underlying bound 1≤Σ a²/(a²+2bc) already appears in Workbook Plus `lean_workbook_plus_81200` (combined index 138521), also other workbook variants. The precise published gap identity and iff are not located.
- ChesneauGapInverseCube: the LHS is related to classical IMO 1995 P2 with abc=1; published gap expression and equality characterization are different and more informative. No prior exact published identity located.
- Additional full canonical corpus audit of batch 03 detected `lean_workbook_plus_58162` index 115483, nearly identical to prior `MarghidanuPowerMonotonicity` (nonnegative variables and r≥s>0 vs our positive variables and r≥s≥0; Lean row omits the stated nonnegativity assumptions). **Retain only as previously-public-proposition verified learning record, not count as a new target.** Other shared Titu supplement formula fragments were inspected as unrelated formulas, not exact prior statements.

The local mathlib, miniF2F/ProofNet and Compfiles title/keyword screens are limited, as are public ATLAS/Trough indexed queries. A negative search does not establish global novelty or absence of paraphrases, unpublished work or inaccessible code. These records report no prior complete exact Lean statement/proof located for the new target.

## Verification

Lean 4.19.0, pinned mathlib c44e0c8ee63ca166450922a373c7409c5d26b00b. Each source file is run independently with `lake env lean -DwarningAsError=true`; explicit axioms audit and SHA256 in VERIFICATION.txt. No sorry, native_decide or custom global axioms.

The title-based checks of local mathlib Mathlib/Archive, miniF2F and ProofNet produced no matches for Shafer–Fink, Kyriakis, Batinetu, Marghidanu, Chesneau, the Ren DOI, or Generalized Gap Identity. Compfiles homepage (https://dwrensha.github.io/compfiles/) literal searches for Shafer, Marghidanu, Chesneau, and Kyriakis returned no matching text; homepage screening does not cover all linked files or semantic variants. Targeted GitHub-indexed ATLAS/Trough searches found only unrelated results.

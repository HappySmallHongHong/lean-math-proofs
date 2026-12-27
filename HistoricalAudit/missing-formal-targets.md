# Blank formal_target field recovery (106 rows)

These are verbatim declaration headers from the already existing repository, not new proofs. Type-level definitions and models are included where audited; dependent local definitions remain in their original modules. A blank field in the historical catalogue is metadata only.

## Batch01 / Austrian2023PreliminaryP1

Source: https://oemo.at/OeMO/solutions/ZWF/2023

Evidence: SOURCES.md#L93; LeanMathProofs/Austrian2023PreliminaryP1.lean

- L27: `theorem solution (a b c d : ℝ) (ha : 0 < a) (ha1 : a < 1) (hb : 0 < b) (hb1 : b < 1) (hc : 0 < c) (hc1 : c < 1) (hd : 0 < d) (hd1 : d < 1) (hsum : a+b+c+d=2) : Real.sqrt (P a b c d) ≤ (a*c+b*d)/2 ∧ (Real.sqrt (P a b c d) = (a*c+b*d)/2 ↔ a^2+c^2=b^2+d^2)`
- L92: `theorem infinite_equality_cases : eqCases.Infinite`

## Batch01 / Austrian2024FinalP1

Source: https://oemo.at/OeMO/solutions/BWF/2024

Evidence: SOURCES.md#L103; LeanMathProofs/Austrian2024FinalP1.lean

- L26: `theorem admissible_iff (C : ℝ) : (∀ x y : ℝ, 0 ≤ F C x y) ↔ -1 ≤ C`
- L41: `theorem least_constant : IsLeast {C : ℝ | ∀ x y : ℝ, 0 ≤ F C x y} (-1)`
- L47: `theorem equality_iff (x y : ℝ) : F (-1) x y = 0 ↔ (x = Real.sqrt (1/3) ∧ y = Real.sqrt (1/3)) ∨ (x = -Real.sqrt (1/3) ∧ y = -Real.sqrt (1/3))`

## Batch01 / Austrian2024JuniorRegionalP1

Source: https://oemo.at/OeMO/Downloads/datei/1186/download

Evidence: README.md#L54; LeanMathProofs/Austrian2024JuniorRegionalP1.lean

- L17: `theorem solution (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (h : x+y=1) : 6 ≤ (x+1)/y+(y+1)/x ∧ ((x+1)/y+(y+1)/x=6 ↔ x=1/2 ∧ y=1/2)`

## Batch01 / Austrian2025PreliminaryP1

Source: https://oemo.at/OeMO/solutions/ZWF/2025

Evidence: SOURCES.md#L113; LeanMathProofs/Austrian2025PreliminaryP1.lean

- L62: `theorem solution (a b c : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) : 4 < (a+b+c)*(a/(b-c)^2 + b/(c-a)^2 + c/(a-b)^2)`

## Batch01 / Austrian2026RegionalP1

Source: https://www.oemo.at/OeMO/Downloads/datei/1457/download

Evidence: SOURCES.md#L122; LeanMathProofs/Austrian2026RegionalP1.lean

- L18: `theorem solution (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h : (a + 4) * (b + 1) = 24) : 13 ≤ a ^ 2 + b ^ 2 ∧ (a ^ 2 + b ^ 2 = 13 ↔ a = 2 ∧ b = 3)`
- L45: `theorem sharp : ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ (a + 4) * (b + 1) = 24 ∧ a^2 + b^2 = 13`

## Batch01 / BMO2025Q1

Source: https://bmos.ukmt.org.uk/home/bmo1-2026.pdf

Evidence: SOURCES.md#L59; LeanMathProofs/BMO2025Q1.lean

- L75: `theorem bmo1_2025_q1 (p n : ℕ) (hp : p.Prime) (hn : 0 < n) : RampSum (p^n) ↔ (p^n ≠ 2 ∧ p^n ≠ 3 ∧ p^n ≠ 4 ∧ p^n ≠ 5 ∧ p^n ≠ 8)`

## Batch02 / AndoShiWuQuartic

Source: https://epa.oszk.hu/05400/05408/00029/pdf/EPA05408_AMAPN_2012_1_21-24.pdf

Evidence: Batch02/README.md#L43; LeanMathProofs/Batch02/AndoShiWuQuartic.lean

- L21: `theorem solution (x y z t : ℝ) : rhs x y z t ≤ lhs x y z t ∧ (lhs x y z t=rhs x y z t ↔ 2*(x^2+y^2+z^2)=t*(x*y+y*z+z*x))`

## Batch02 / COMC2026C4b

Source: https://cms.math.ca/wp-content/uploads/2026/11/COMC-2026-Problems-en.pdf#page=5

Evidence: Batch02/discrete-sources.md#L41; LeanMathProofs/Batch02/COMC2026C4b.lean

- L48: `theorem solution : Nat.card { f : D → D // Good f } = 2025`

## Batch02 / ChesneauOneParameter1

Source: https://www.research-publication.com/jcsam/uploads/papers/vol-08/iss-02/JCSAM-2026-N02-03.pdf

Evidence: Batch02/analysis-sources.md#L19; LeanMathProofs/Batch02/ChesneauOneParameter1.lean

- L29: `theorem solution (a b c t : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) (ht : -2<t) : t/(t+2)*(a+b+c) ≤ (a^2*(a+b*t-b))/(a^2+a*b*t+b^2)+(b^2*(b+c*t-c))/(b^2+b*c*t+c^2)+(c^2*(c+a*t-a))/(c^2+c*a*t+a^2)`

## Batch02 / ChesneauOneParameter2

Source: https://www.research-publication.com/jcsam/uploads/papers/vol-08/iss-02/JCSAM-2026-N02-03.pdf

Evidence: Batch02/analysis-sources.md#L20; LeanMathProofs/Batch02/ChesneauOneParameter2.lean

- L29: `theorem solution (a b c t : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) (ht : -2<t) : t/(t+2)*(a+b+c) ≤ (a^3+a^2*b*t+a^2*b+a*b^2*t-b^3)/(a^2+a*b*t+2*a*b+b^2*t+2*b^2)+(b^3+b^2*c*t+b^2*c+b*c^2*t-c^3)/(b^2+b*c*t+2*b*c+c^2*t+2*c^2)+(c^3+c^2*a*t+c^2*a+c*a^2*t-a^3)/(c^2+c*a*t+2*c*a+a^2*t+2*a^2)`

## Batch02 / ChesneauOneParameter3

Source: https://www.research-publication.com/jcsam/uploads/papers/vol-08/iss-02/JCSAM-2026-N02-03.pdf

Evidence: Batch02/analysis-sources.md#L21; LeanMathProofs/Batch02/ChesneauOneParameter3.lean

- L29: `theorem solution (a b c t : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) (ht : -2<t) : t/(t+2)*(a+b+c) ≤ (a^2*(a*t+a+b*t))/(a^2*t+2*a^2+a*b*t+2*a*b+b^2)+(b^2*(b*t+b+c*t))/(b^2*t+2*b^2+b*c*t+2*b*c+c^2)+(c^2*(c*t+c+a*t))/(c^2*t+2*c^2+c*a*t+2*c*a+a^2)`

## Batch02 / ChesneauPublishedConjecture

Source: https://www.research-publication.com/jcsam/uploads/papers/vol-08/iss-02/JCSAM-2026-N02-03.pdf

Evidence: Batch02/analysis-sources.md#L22; LeanMathProofs/Batch02/ChesneauPublishedConjecture.lean

- L29: `theorem solution (a b c t : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) (ht : -2<t) : (2*t+3)/(t+2)*(a+b+c) ≤ (a^3+a^2*b*t+a*b^2*t+a*b^2+b^3)/(a^2+a*b*t+b^2)+(b^3+b^2*c*t+b*c^2*t+b*c^2+c^3)/(b^2+b*c*t+c^2)+(c^3+c^2*a*t+c*a^2*t+c*a^2+a^3)/(c^2+c*a*t+a^2)`

## Batch02 / ChesneauTitu1

Source: https://www.research-publication.com/jcsam/uploads/papers/vol-08/iss-02/JCSAM-2026-N02-05.pdf

Evidence: Batch02/analysis-sources.md#L40; LeanMathProofs/Batch02/ChesneauTitu1.lean

- L26: `theorem solution (a b c k : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) (hk : 0<k) : (a^2+b^2+c^2)/(k+1) ≤ a^3/(b+k*c)+b^3/(c+k*a)+c^3/(a+k*b)`

## Batch02 / ChesneauTitu2

Source: https://www.research-publication.com/jcsam/uploads/papers/vol-08/iss-02/JCSAM-2026-N02-05.pdf

Evidence: Batch02/analysis-sources.md#L41; LeanMathProofs/Batch02/ChesneauTitu2.lean

- L26: `theorem solution (a b c k : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) (hk : 0<k) : (a^2+b^2+c^2)/(k+2) ≤ a^4/(a^2+k*a*b+b^2)+b^4/(b^2+k*b*c+c^2)+c^4/(c^2+k*c*a+a^2)`

## Batch02 / ChesneauTitu3

Source: https://www.research-publication.com/jcsam/uploads/papers/vol-08/iss-02/JCSAM-2026-N02-05.pdf

Evidence: Batch02/analysis-sources.md#L42; LeanMathProofs/Batch02/ChesneauTitu3.lean

- L26: `theorem solution (a b c k : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) (hk : 0<k) : (a^2+b^2+c^2)/(2*k+1) ≤ a^4/(a^2+k*(a*b+b*c))+b^4/(b^2+k*(b*c+c*a))+c^4/(c^2+k*(c*a+a*b))`

## Batch02 / ChesneauTwoParameter1

Source: https://www.research-publication.com/jcsam/uploads/papers/vol-08/iss-02/JCSAM-2026-N02-08.pdf

Evidence: Batch02/analysis-sources.md#L54; LeanMathProofs/Batch02/ChesneauTwoParameter1.lean

- L25: `theorem solution (a b c k l : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) (hk : 0≤k) (hl : 0≤l) : (2-l)/(2+k)*(a+b+c) ≤ (a*(a^2+(1-l)*b^2))/(a^2+k*a*b+b^2)+(b*(b^2+(1-l)*c^2))/(b^2+k*b*c+c^2)+(c*(c^2+(1-l)*a^2))/(c^2+k*c*a+a^2)`

## Batch02 / ChesneauTwoParameter3

Source: https://www.research-publication.com/jcsam/uploads/papers/vol-08/iss-02/JCSAM-2026-N02-08.pdf

Evidence: Batch02/analysis-sources.md#L55; LeanMathProofs/Batch02/ChesneauTwoParameter3.lean

- L25: `theorem solution (a b c k l : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) (hk : 0≤k) (hl : 0≤l) : (2-l)/(2+k)*(a+b+c) ≤ (a*(2*a^2+a*b*(2-l)+b^2*(1-l)))/((2+k)*a*(a+b)+b^2)+(b*(2*b^2+b*c*(2-l)+c^2*(1-l)))/((2+k)*b*(b+c)+c^2)+(c*(2*c^2+c*a*(2-l)+a^2*(1-l)))/((2+k)*c*(c+a)+a^2)`

## Batch03 / Crux5182EulerLine

Source: https://cms.math.ca/wp-content/uploads/2026/12/Wholeissue_52_9_v2.pdf

Evidence: Batch03/journal-geometry-sources.md#L3; LeanMathProofs/Batch03/Crux5182EulerLine.lean

- L18: `theorem perpendicular_bisector_distance_iff (l x y b1 c1 o h : ℝ) (hl : 0<l) (hx : x≠0) (hxl : x≠l) (hy : y≠0) (hb1 : (b1-x)^2+y^2=(b1-l)^2) (hc1 : (c1-x)^2+y^2=c1^2) (ho : (l/2-x)^2+(o-y)^2=(l/2)^2+o^2) (hh : (x-l)*x+y*h=0) : |b1-c1|=l ↔ o=h ∨ (o+h)/2=0`

## Batch03 / Crux5189TrigEquation

Source: https://cms.math.ca/wp-content/uploads/2026/12/Wholeissue_52_9_v2.pdf

Evidence: Batch03/journal-geometry-sources.md#L4; LeanMathProofs/Batch03/Crux5189TrigEquation.lean

- L15: `theorem solution_iff (x : ℝ) (hl : -(π/4)<x) (hu : x<π/4) : 1/(1+√2*sin x)+1/(1+√2*cos x)=2 ↔ x=-(π/12)`

## Batch04 / Crux5169

Source: https://cms.math.ca/wp-content/uploads/2026/09/Wholeissue_52_7_2.pdf#page=33

Evidence: Batch04/replacement-sources.md#L1; LeanMathProofs/Batch04/Crux5169.lean

- L12: `theorem crux5169 (n : ℕ) (hn : 3≤n) : (∀ x : Fin n → ℝ, (∀ i, 0≤x i ∧ x i≤1) → objective n x ≤ (1+Real.sqrt ((n:ℝ)+1))/2) ∧ (∃ x : Fin n → ℝ, (∀ i, 0≤x i ∧ x i≤1) ∧ objective n x=(1+Real.sqrt ((n:ℝ)+1))/2)`

## Batch10 / AljawiProjectionRefinedSchwarz

Source: https://doi.org/10.3934/math.2025907 ; https://www.aimspress.com/aimspress-data/math/2025/9/PDF/math-10-09-907.pdf#page=6

Evidence: Batch10/analysis-sources.md#L8; LeanMathProofs/Batch10/AljawiProjectionRefinedSchwarz.lean

- L9: `theorem solution (P : E→ₗ[ℂ] E) (hid : ∀ x , P (P x)=P x) (hself : ∀ x y , ⟪P x , y⟫=⟪x , P y⟫) (x y : E) (f : ℝ→ℝ) {α r : ℝ} (hα : α∈Set.Icc 0 1) (hf : ∀ t∈Set.Icc (0:ℝ) 1 , 0≤f t ∧ f t≤1 ∧ f t+f (1-t)=1) (hr : 0<r) : let A`

## Batch10 / AlzerVolkmerLambertSuperadditive

Source: https://doi.org/10.1007/s11139-026-01365-x

Evidence: Batch10/analysis-sources.md#L14; LeanMathProofs/Batch10/AlzerVolkmerLambertSuperadditive.lean

- L73: `theorem solution {x y : ℝ} (hx : x∈Set.Ioo 0 1) (hy : y∈Set.Ioo 0 1) : L (1-x)+L (1-y)<L (1-x*y)`

## Batch10 / CringanuGammaFiniteProduct

Source: https://doi.org/10.1155/jom/5073580 ; https://onlinelibrary.wiley.com/doi/pdfdirect/10.1155/jom/5073580#page=4

Evidence: Batch10/analysis-sources.md#L15; LeanMathProofs/Batch10/CringanuGammaFiniteProduct.lean

- L96: `theorem solution {a : ℝ} (ha : 0<a) (ha1 : a<1) {n : ℕ} (hn : 0<n) : a/(n:ℝ)^(1-a)≤P a n ∧ P a n<(1/Gamma a)/(n:ℝ)^(1-a)`
- L112: `theorem sharp {a : ℝ} (ha : 0<a) (ha1 : a<1) : (∀ A : ℝ, (∀ n:ℕ, 0<n → A/(n:ℝ)^(1-a)≤P a n) → A≤a) ∧ (∀ B : ℝ, (∀ n:ℕ, 0<n → P a n≤B/(n:ℝ)^(1-a)) → 1/Gamma a≤B)`
- L154: `theorem source_statement {k i n : ℕ} (hk : 2≤k) (hi : 0 < i) (hik : i < k) (hn : 0 < n) : let a`

## Batch10 / HorvathThreeVectorSchwarz

Source: https://doi.org/10.7153/mia-18-81 ; https://files.ele-math.com/articles/mia-18-81.pdf#page=2 ; https://doi.org/10.1016/j.spl.2026.110691

Evidence: Batch10/analysis-sources.md#L7; LeanMathProofs/Batch10/HorvathThreeVectorSchwarz.lean

- L59: `theorem solution (u v w : E) (hu : u≠0) (hv : v≠0) (hw : w≠0) : let a`

## Batch10 / LahwateMConvexMajorization

Source: https://files.ele-math.com/articles/jmi-19-34.pdf#page=12

Evidence: Batch10/analysis-sources.md#L10; LeanMathProofs/Batch10/LahwateMConvexMajorization.lean

- L76: `theorem solution {f φ : ℝ→ℝ} {J : Set ℝ} {m B u v k e : ℝ} (hm : m∈Set.Icc 0 1) (hf : MConvex f m B) (hfp : ∀ x∈Set.Icc 0 B,0≤f x) (hu : u∈Set.Icc 0 B) (hv : v∈Set.Icc 0 B) (hk : 0≤k) (hke : k≤e) (he : 0<e) (he1 : e<1) (hφ : ConvexOn ℝ J φ) (hφm : MonotoneOn φ J) (hJ : A f m u v k∈J ∧ (k/e)*Z f m u v e∈J ∧ Z f m u v k∈J ∧ (k/e)*A f m u v e∈J) (hJ'' : A f m v u (1-k)∈J ∧ Z f m v u (1-k)∈J ∧ ((1-k)/(1-e))*A f m v u (1-e)∈J ∧ ((1-k)/(1-e))*Z f m v u (1-e)∈J) : φ (Z f m u v k)+φ ((k/e)*A f m u v e)-φ ((k/e)*Z f m u v e)≤φ (A f m u v k) ∧ φ (A f m v u (1-k))≤φ (Z f m v u (1-k))+ φ (((1-k)/(1-e))*A f m v u (1-e))-φ (((1-k)/(1-e))*Z f m v u (1-e))`

## Batch10 / LahwateMDyadicRefinement

Source: https://doi.org/10.7153/jmi-2025-19-34 ; https://files.ele-math.com/articles/jmi-19-34.pdf#page=5

Evidence: Batch10/analysis-sources.md#L9; LeanMathProofs/Batch10/LahwateMDyadicRefinement.lean

- L11: `theorem solution {f : ℝ→ℝ} {m B u v t : ℝ} (hm : m∈Set.Icc 0 1) (hf : MConvex f m B) (hu : u∈Set.Icc 0 B) (hv : v∈Set.Icc 0 B) (N : ℕ) (ht : 0≤t) (htN : t≤1/(2:ℝ)^N) : f (t*u+m*(1-t)*v)+ (∑ k ∈ range N, (2:ℝ)^(k+1)*t* ((m*f v+f ((m*((2:ℝ)^k-1)*v+u)/(2:ℝ)^k))/2- f ((m*((2:ℝ)^(k+1)-1)*v+u)/(2:ℝ)^(k+1))))≤t*f u+m*(1-t)*f v`

## Batch10 / ParaHyperbolicCusaLazarevic

Source: https://www.mdpi.com/2075-1680/15/6/389

Evidence: Batch10/analysis-sources.md#L12; LeanMathProofs/Batch10/ParaHyperbolicCusaLazarevic.lean

- L7: `theorem solution {x y : ℝ} (hy : 0<y) (hy1 : y<1) (hx : x=y-y^3/3) : 1+y^2>1+y^2-2*x^2/3 ∧ 1+y^2-2*x^2/3>y/x ∧ y/x>(1+y^2+2)/3 ∧ (1+y^2+2)/3>(1+y^2)^(1/3:ℝ) ∧ (x<1/3 → (3*(1+y^2)+6+2*x^4)/9>y/x)`

## Batch10 / ParaHyperbolicWilker

Source: https://doi.org/10.3390/axioms15060389 ; https://www.mdpi.com/2075-1680/15/6/389

Evidence: Batch10/analysis-sources.md#L11; LeanMathProofs/Batch10/ParaHyperbolicWilker.lean

- L15: `theorem root_exists (x : ℝ) (hx : x∈Ioo 0 (2/3)) : ∃! y : ℝ, y∈Ioo 0 1 ∧ x=y-y^3/3`
- L28: `theorem solution {x y : ℝ} (hy : 0<y) (hy1 : y<1) (hx : x=y-y^3/3) : 3<2*y/x+(y/(1+y^2))/x ∧ 2<(y/x)^2+(y/(1+y^2))/x`

## Batch10 / ParaHyperbolicWuDebnah

Source: https://www.mdpi.com/2075-1680/15/6/389

Evidence: Batch10/analysis-sources.md#L13; LeanMathProofs/Batch10/ParaHyperbolicWuDebnah.lean

- L6: `theorem exact_gap {x y : ℝ} (hy : 0<y) (hx : x=y-y^3/3) : 2-((x/y)^2+x/(y/(1+y^2)))=2*y^4/9`
- L11: `theorem solution {x y : ℝ} (hy : 0<y) (_hy1 : y<1) (hx : x=y-y^3/3) : (x/y)^2+x/(y/(1+y^2))<2`

## Batch10 / PecaricCsiszarConvexComparison

Source: https://doi.org/10.3390/axioms14080563 ; https://www.mdpi.com/2075-1680/14/8/563

Evidence: Batch10/analysis-sources.md#L16; LeanMathProofs/Batch10/PecaricCsiszarConvexComparison.lean

- L41: `theorem solution {ι κ : Type*} [Fintype ι] [Fintype κ] {f : ℝ→ℝ} (hf : ConvexOn ℝ (Ici 0) f) (p q : ι→ℝ) (P Q : κ→ℝ) (hp : ∀ i,0≤p i) (hP : ∀ i,0≤P i) (hq : ∀ i,0<q i) (hQ : ∀ i,0<Q i) (hps : ∑ i,p i=1) (hqs : ∑ i,q i=1) (hPs : ∑ i,P i=1) (hQs : ∑ i,Q i=1) {a b : ℝ} (ha : 0≤a) (ha1 : a≤1) (hb1 : 1≤b) (hinside : ∀ i,a≤p i/q i∧p i/q i≤b) (houtside : ∀ i,P i/Q i≤a ∨ b≤P i/Q i) : divergence f p q≤divergence f P Q`

## Batch11 / AliBibiReflectedEndpointCap

Source: https://doi.org/10.1186/s13660-025-03418-z

Evidence: Batch11/analysis-sources.md#L13; LeanMathProofs/Batch11/AliBibiReflectedEndpointCap.lean

- L33: `theorem solution {ι : Type*} [Fintype ι] [Nonempty ι] (h f : ℝ→ℝ) (a b : ℝ) (hab : a≤b) (x w : ι→ℝ) (hw : ∀ i,0≤w i) (hs : ∑ i,w i=1) (hx : ∀ i,x i∈Icc a b) (hn : ∀ t≥0,0≤h t) (hfpos : ∀ t∈Icc a b,0≤f t) (hne : ∃ t≥0,0<h t) : ((∀ u∈Icc a b,∀ v∈Icc a b,∀ t∈Set.Ioo 0 1,f ((1-t)*u+t*v)≤h (1-t)*f u+h t*f v) → (∀ t∈Set.Ioo 0 1,h (1-t)+h t≤1) → (∀ u≥0,∀ v≥0,h u+h v≤h (u+v)) → (∀ u≥0,∀ v≥0,h u*h v≤h (u*v)) → ∑ i,h (w i)*(f (x i)+f (a+b-x i))≤f a+f b) ∧ ((∀ u∈Icc a b,∀ v∈Icc a b,∀ t∈Set.Ioo 0 1,h (1-t)*f u+h t*f v≤f ((1-t)*u+t*v)) → (∀ t∈Set.Ioo 0 1,1≤h (1-t)+h t) → (∀ u≥0,∀ v≥0,h (u+v)≤h u+h v) → (∀ u≥0,∀ v≥0,h (u*v)≤h u*h v) → f a+f b≤∑ i,h (w i)*(f (x i)+f (a+b-x i)))`

## Batch11 / BagulSinSinhRatioSymmetric

Source: https://doi.org/10.7153/jmi-2022-16-83 ; https://files.ele-math.com/articles/jmi-16-83.pdf#page=6

Evidence: Batch11/analysis-sources.md#L12; LeanMathProofs/Batch11/BagulSinSinhRatioSymmetric.lean

- L25: `theorem solution : StrictMonoOn tau (Ioo 0 (π/2))`

## Batch11 / JakseticFiniteZetaRatio

Source: https://files.ele-math.com/articles/mia-21-42.pdf#page=8

Evidence: Batch11/analysis-sources.md#L15; LeanMathProofs/Batch11/JakseticFiniteZetaRatio.lean

- L9: `theorem solution (N : ℕ) (hN : 0<N) (q : ℝ) (hq : 0≤q) : Antitone (fun s : ℝ=>zeta N (s-1) q/zeta N s q)`

## Batch11 / JakseticZipfLogSubadditive

Source: https://doi.org/10.7153/mia-2018-21-42 ; https://files.ele-math.com/articles/mia-21-42.pdf#page=7

Evidence: Batch11/analysis-sources.md#L14; LeanMathProofs/Batch11/JakseticZipfLogSubadditive.lean

- L10: `theorem solution (N k : ℕ) (hN : 0<N) (hk : 0<k) (_hkN : k≤N) (q r s : ℝ) (hq : 0≤q) (hr : 0<r) (hs : 0<s) : (N:ℝ)*pmf N k (s+r) q≤((N:ℝ)*pmf N k s q)*((N:ℝ)*pmf N k r q)`

## Batch11 / MatkovicResidualJensen

Source: https://doi.org/10.7153/jmi-01-06 ; https://files.ele-math.com/articles/jmi-01-06.pdf#page=2

Evidence: Batch11/analysis-sources.md#L10; LeanMathProofs/Batch11/MatkovicResidualJensen.lean

- L8: `theorem solution {ι κ E : Type*} [Fintype ι] [Fintype κ] [AddCommGroup E] [Module ℝ E] {U : Set E} {f : E→ℝ} (hf : ConvexOn ℝ U f) (p : ι→ℝ) (w : κ→ℝ) (x : ι→E) (l : κ→ι→ℝ) (hw : ∀ j,0≤w j) (hx : ∀ i,x i∈U) (hl : ∀ j i,0≤l j i) (hls : ∀ j,∑ i,l j i=1) (hp : ∀ i,∑ j,w j≤p i) (hD : 0<(∑ i,p i)-(∑ j,w j)) : let y (j : κ)`

## Batch11 / MatkovicResidualJensenConverse

Source: https://files.ele-math.com/articles/jmi-01-06.pdf#page=4

Evidence: Batch11/analysis-sources.md#L11; LeanMathProofs/Batch11/MatkovicResidualJensenConverse.lean

- L9: `theorem solution {ι κ E : Type*} [Fintype ι] [Fintype κ] [AddCommGroup E] [Module ℝ E] {U : Set E} {f : E→ℝ} (hf : ConvexOn ℝ U f) (p : ι→ℝ) (w : κ→ℝ) (x : ι→E) (y : κ→E) (_hp : ∀ i,0≤p i) (hw : ∀ j,0≤w j) (_hx : ∀ i,x i∈U) (hy : ∀ j,y j∈U) (hW : 0<∑ j,w j) (hD : 0<(∑ i,p i)-(∑ j,w j)) (hres : ((∑ i,p i)-(∑ j,w j))⁻¹ • ((∑ i,p i • x i)-(∑ j,w j • y j))∈U) : let P`

## Batch11 / NikolovaTwoFunctionalChebyshev

Source: https://files.ele-math.com/articles/mia-19-10.pdf ; https://doi.org/10.7153/mia-19-10 ; https://files.ele-math.com/articles/mia-19-10.pdf#page=3

Evidence: Batch11/analysis-sources.md#L8; LeanMathProofs/Batch11/NikolovaTwoFunctionalChebyshev.lean

- L24: `theorem solution {E : Type*} (L : Submodule ℝ (E→ℝ)) (A B : (E→ℝ)→ℝ) (hA : PosLin L A) (hB : PosLin L B) (p q f g : E→ℝ) (hp : p∈L) (hq : q∈L) (hp0 : ∀ x,0≤p x) (hq0 : ∀ x,0≤q x) (hpf : p*f∈L) (hpg : p*g∈L) (hqf : q*f∈L) (hqg : q*g∈L) (hpfg : p*f*g∈L) (hqfg : q*f*g∈L) : ((∀ x y,0≤(f x-f y)*(g x-g y)) → A (p*f)*B (q*g)+A (p*g)*B (q*f)≤A (p*f*g)*B q+A p*B (q*f*g)) ∧ ((∀ x y,(f x-f y)*(g x-g y)≤0) → A (p*f*g)*B q+A p*B (q*f*g)≤A (p*f)*B (q*g)+A (p*g)*B (q*f))`

## Batch11 / NikolovaTwoFunctionalGruss

Source: https://files.ele-math.com/articles/mia-19-10.pdf ; https://files.ele-math.com/articles/mia-19-10.pdf#page=10

Evidence: Batch11/analysis-sources.md#L9; LeanMathProofs/Batch11/NikolovaTwoFunctionalGruss.lean

- L37: `theorem solution {E : Type*} (L : Submodule ℝ (E→ℝ)) (A B : (E→ℝ)→ℝ) (hA : PosLin L A) (hB : PosLin L B) (p q f g : E→ℝ) (hp : p∈L) (hq : q∈L) (hp0 : ∀ x,0≤p x) (hq0 : ∀ x,0≤q x) (hpf : p*f∈L) (hpg : p*g∈L) (hqf : q*f∈L) (hqg : q*g∈L) (hpfg : p*f*g∈L) (hqfg : q*f*g∈L) (hpff : p*f*f∈L) (hpgg : p*g*g∈L) (hqff : q*f*f∈L) (hqgg : q*g*g∈L) : T A B p q f g ^2≤T A B p q f f*T A B p q g g`

## Batch11 / UmeExponentialPair

Source: https://files.ele-math.com/articles/mia-05-69.pdf ; https://files.ele-math.com/articles/mia-05-69.pdf#page=1

Evidence: Batch11/analysis-sources.md#L7; LeanMathProofs/Batch11/UmeExponentialPair.lean

- L7: `theorem solution (a b c d x : ℝ) (ha : 1<a) (hc : 1<c) (hb : 0<b) (hb1 : b<1) (hd : 0<d) (_hd1 : d<1) (_hab1 : a*b≤1) (hs : 2<c+d) (hprod : 1≤a^(c-1)*(a*b)^d) (hx : 0≤x) : 1<(c-1)*a^x+d*(a*b)^x`

## Batch12 / AdelekeNeumannDSet

Source: https://arxiv.org/html/2502.09881v1#S2

Evidence: Batch12/axiom-geometry-sources.md#L7; LeanMathProofs/Batch12/AdelekeNeumannDSet.lean

- L21: `theorem transitivity {D : α → α → α → α → Prop} (h : IsDSet D) {a b x y z : α} (hxy : D a b x y) (hyz : D a b y z) : D a b x z`
- L35: `theorem split_model : IsDSet split`
- L41: `theorem genuine_split : split 0 1 2 3 ∧ ¬ split 0 2 1 3`

## Batch12 / ClosedWeakHierarchy

Source: https://doi.org/10.26493/2590-9770.1260.989 ; https://scispace.com/pdf/axiomatic-characterization-of-transit-functions-of-weak-3sl43csxk3.pdf

Evidence: Batch12/axiom-geometry-sources.md#L9; LeanMathProofs/Batch12/ClosedWeakHierarchy.lean

- L27: `theorem wh_iff_no_triangle (F : Finset (Finset α)) : WH F ↔ NoTrianglePattern F`
- L67: `theorem triple_helly {F : Finset (Finset α)} (h : IsClosedWeakHierarchy F) {A B C : Finset α} (ha : A ∈ F) (hb : B ∈ F) (hc : C ∈ F) (hab : (A ∩ B).Nonempty) (hac : (A ∩ C).Nonempty) (hbc : (B ∩ C).Nonempty) : (A ∩ B ∩ C).Nonempty`
- L77: `theorem triple_cluster {F : Finset (Finset α)} (h : IsClosedWeakHierarchy F) {A B C : Finset α} (ha : A ∈ F) (hb : B ∈ F) (hc : C ∈ F) (hab : (A ∩ B).Nonempty) (hac : (A ∩ C).Nonempty) (hbc : (B ∩ C).Nonempty) : A ∩ B ∩ C ∈ F`
- L86: `theorem family_model : IsClosedWeakHierarchy family`
- L94: `theorem model_not_hierarchy : ({0, 1} : Finset (Fin 3)) ∈ family ∧ ({1, 2} : Finset (Fin 3)) ∈ family ∧ ¬ ({0, 1} : Finset (Fin 3)) ⊆ {1, 2} ∧ ¬ ({1, 2} : Finset (Fin 3)) ⊆ {0, 1} ∧ (({0, 1} : Finset (Fin 3)) ∩ {1, 2}).Nonempty`

## Batch12 / CourcelleQuasiTree

Source: https://lmcs.episciences.org/7150/pdf#page=12 ; https://doi.org/10.23638/LMCS-17(1:11

Evidence: Batch12/axiom-geometry-sources.md#L5; LeanMathProofs/Batch12/CourcelleQuasiTree.lean

- L35: `theorem median_unique {B : α → α → α → Prop} (h : IsQuasiTree B) {x y z w v : α} (hw : Median B x y z w) (hv : Median B x y z v) : w = v`
- L42: `theorem noncollinear_unique_median {B : α → α → α → Prop} (h : IsQuasiTree B) {x y z : α} (hd : x ≠ y ∧ x ≠ z ∧ y ≠ z) (hn : ¬ Collinear B x y z) : ∃! w, Median B x y z w`
- L51: `theorem star_model : IsQuasiTree star`
- L61: `theorem star_leaves : ¬ Collinear star 1 2 3 ∧ Median star 1 2 3 0`

## Batch12 / WeakBetweennessFrame

Source: https://doi.org/10.1017/jsl.2023.86 ; https://www.cambridge.org/core/services/aop-cambridge-core/content/view/3604C3C5D36F47A9F37F1692663B39D9/S0022481223000865a.pdf/betweenness-algebras.pdf#page=5

Evidence: Batch12/axiom-geometry-sources.md#L3; LeanMathProofs/Batch12/WeakBetweennessFrame.lean

- L21: `theorem bt3_iff (B : α → α → α → Prop) (h2 : BT2 B) : BT3 B ↔ BTW B ∧ C B`
- L45: `theorem example_weak : IsWeak exampleB`
- L53: `theorem example_not_bt3 : ¬ BT3 exampleB`

## Batch13 / ArdilaSemimatroid

Source: https://fardila.com/Articles/semimat.pdf

Evidence: Batch13/axiom-geometry-sources.md#L8; LeanMathProofs/Batch13/ArdilaSemimatroid.lean

- L21: `theorem central_union_rank {C : Finset (Finset α)} {r : Finset α → ℕ} (h : IsSemimatroid C r) {X Y : Finset α} (hx : X ∈ C) (hy : Y ∈ C) (he : r X = r (X ∩ Y)) : X ∪ Y ∈ C ∧ r (X ∪ Y) = r Y`
- L30: `theorem rank_increment {C : Finset (Finset α)} {r : Finset α → ℕ} (h : IsSemimatroid C r) {X : Finset α} {x : α} (hi : insert x X ∈ C) : r (insert x X) = r X ∨ r (insert x X) = r X + 1`
- L50: `theorem model : IsSemimatroid central Finset.card`
- L58: `theorem not_all_central : ({0,1} : Finset (Fin 2)) ∉ central`

## Batch13 / BankstonAdditiveRoadSystem

Source: https://www.mscsnet.mu.edu/~paul/Paper/bmat-road022114.pdf

Evidence: Batch13/axiom-geometry-sources.md#L5; LeanMathProofs/Batch13/BankstonAdditiveRoadSystem.lean

- L27: `theorem disjunctive (R : Finset (Finset α)) (ha : Additive R) {a x b c : α} (h : Btw R a x b) : Btw R a x c ∨ Btw R c x b`
- L43: `theorem separative_iff (R : Finset (Finset α)) : Separative R ↔ Antisymmetric R`
- L66: `theorem road_model : IsRoad roads`
- L72: `theorem additive_model : Additive roads`
- L74: `theorem separative_model : Separative roads`
- L75: `theorem nontrivial_between : Btw roads 0 1 2 ∧ ¬ Btw roads 0 2 1`

## Batch13 / CameronPartialQuadrangle

Source: https://cage.ugent.be/geometry/Files/287/IntriguingSetsofPQfinal.pdf

Evidence: Batch13/axiom-geometry-sources.md#L11; LeanMathProofs/Batch13/CameronPartialQuadrangle.lean

- L38: `theorem common_adjacent {s t μ : ℕ} (h : IsPartialQuadrangle I s t μ) {p q : P} (hpq : Adj I p q) : (common I p q).card = s-1`
- L63: `theorem cycle_model : IsPartialQuadrangle cycleI 1 1 1`
- L74: `theorem proper_example : ¬ cycleI 0 2 ∧ ¬ ∃ q, cycleI q 2 ∧ Adj cycleI 0 q`

## Batch13 / ChepoiS3Convexity

Source: https://arxiv.org/pdf/2405.07512

Evidence: Batch13/axiom-geometry-sources.md#L14; LeanMathProofs/Batch13/ChepoiS3Convexity.lean

- L27: `theorem exists_semispace {C : Finset (Finset α)} {A : Finset α} {x : α} (ha : A ∈ C) (hx : x ∉ A) : ∃ S, Semispace C x S ∧ A ⊆ S`
- L40: `theorem s3_iff_semispaces (C : Finset (Finset α)) : S3 C ↔ ∀ x S, Semispace C x S → Halfspace C S`
- L52: `theorem halfspace_separation_characterization (C : Finset (Finset α)) : S3 C ↔ ∀ A ∈ C, ∀ x : α, x ∈ A ↔ ∀ H, Halfspace C H → A ⊆ H → x ∈ H`
- L77: `theorem square_model : IsConvexity squareConvex`
- L84: `theorem square_s3 : S3 squareConvex`
- L85: `theorem diagonal_not_convex : ({0,2} : Finset (Fin 4)) ∉ squareConvex`

## Batch14 / DembowskiSemiaffinePlane

Source: https://doi.org/10.1017/CBO9780511666919.006

Evidence: Batch14/README.md#L73; LeanMathProofs/Batch14/DembowskiSemiaffinePlane.lean

- L28: `theorem puncture_semiaffine (o : P) (hpair : ∀ p q : P, p ≠ q → ∃ l : L, I p l ∧ I q l) (hunique : ∀ p q : P, p ≠ q → ∀ l m : L, I p l → I q l → I p m → I q m → l = m) (hmeet : ∀ l m : L, ∃ p, I p l ∧ I p m) (htwo : ∀ l : L, ∃ p q : P, p ≠ q ∧ p ≠ o ∧ q ≠ o ∧ I p l ∧ I q l) (htriangle : Triangle (Puncture I o)) : IsSemiaffine (Puncture I o)`
- L65: `theorem punctured_fano : IsSemiaffine model`
- L72: `theorem not_projective : ¬ Meet model 0 1`
- L76: `theorem not_affine : ¬ ∃ m : Fin 7, model 1 m ∧ ¬ Meet model 3 m`

## Batch14 / DragomirPAngularLower

Source: https://files.ele-math.com/articles/mia-12-30.pdf#page=5

Evidence: Batch14/README.md#L43; LeanMathProofs/Batch14/DragomirPAngularLower.lean

- L33: `theorem solution (x y:E) (_hx:x≠0) (_hy:y≠0) (p:ℝ) : let a`

## Batch14 / DragomirPAngularUpper

Source: https://files.ele-math.com/articles/mia-12-30.pdf#page=3

Evidence: Batch14/README.md#L44; LeanMathProofs/Batch14/DragomirPAngularUpper.lean

- L36: `theorem solution (x y:E) (_hx:x≠0) (_hy:y≠0) (p:ℝ) : let a`

## Batch14 / GoswamiApproxConvexClosure

Source: https://files.ele-math.com/articles/jmi-17-31.pdf#page=5

Evidence: Batch14/README.md#L45; LeanMathProofs/Batch14/GoswamiApproxConvexClosure.lean

- L11: `theorem solution {ι:Type*} [Nonempty ι] (I:Set ℝ) (hI:Convex ℝ I) (F:ι→ℝ→ℝ) (φ:ℝ→ℝ) (hf:∀ i, AC I (F i) φ) : ((∀ x∈I,BddAbove (range (fun i=>F i x))) → AC I (fun x=>sSup (range (fun i=>F i x))) φ) ∧ ((∀ x∈I,BddBelow (range (fun i=>F i x))) → (∀ i j, (∀ x∈I,F i x≤F j x)∨(∀ x∈I,F j x≤F i x)) → AC I (fun x=>sInf (range (fun i=>F i x))) φ)`

## Batch14 / GoswamiApproxConvexComposition

Source: https://files.ele-math.com/articles/jmi-17-31.pdf#page=5

Evidence: Batch14/README.md#L46; LeanMathProofs/Batch14/GoswamiApproxConvexComposition.lean

- L8: `theorem solution (I:Set ℝ) (f φ g:ℝ→ℝ) (hf:AC I f φ) (hg:Monotone g) (hadd:∀ a b:ℝ,g (a+b)≤g a+g b) (hmul:∀ (t a:ℝ),0≤t→g (t*a)≤t*g a) : AC I (g∘f) (g∘φ)`

## Batch14 / GoswamiApproxConvexCriterion

Source: https://files.ele-math.com/articles/jmi-17-31.pdf#page=6

Evidence: Batch14/README.md#L47; LeanMathProofs/Batch14/GoswamiApproxConvexCriterion.lean

- L19: `theorem solution (I:Set ℝ) (hI:Convex ℝ I) (hopen:∀ u∈I,(∃ x∈I,x<u)∧(∃ y∈I,u<y)) (f φ:ℝ→ℝ) (hφ:0≤φ 0) : (AC I f φ ↔ Slope I f φ) ∧ (AC I f φ ↔ Support I f φ) ∧ (AC I f φ ↔ Jensen I f φ)`

## Batch14 / GoswamiGammaFinite

Source: https://files.ele-math.com/articles/jmi-17-31.pdf#page=12

Evidence: Batch14/README.md#L48; LeanMathProofs/Batch14/GoswamiGammaFinite.lean

- L11: `theorem solution (f:ℝ→ℝ) (L:ℝ) (hf:Gamma f L) (u:ℕ→ℝ) (n:ℕ) (hu:0≤u 0) (hp:∀ i : ℕ, 0 < i → i ≤ n → 0 < u i) (hs:(∑ i∈range (n+1),u i)<L) : f (∑ i∈range (n+1),u i) ≤ f (u 0) + ∑ i∈range n, (2*(∑ j∈range (i+1),u j)+u (i+1))/u (i+1)*f (u (i+1))`

## Batch14 / GoswamiGammaPower

Source: https://files.ele-math.com/articles/jmi-17-31.pdf#page=12

Evidence: Batch14/README.md#L49; LeanMathProofs/Batch14/GoswamiGammaPower.lean

- L9: `theorem solution (p:ℝ) : Gamma (P p) ↔ p≤2`

## Batch14 / OrdinalFairAssignment

Source: https://www.wzb.eu/system/files/docs/ende/wett/hhkku-te-2014.pdf#page=7

Evidence: Batch14/axiom-ordinal-fairness-source.md#L1; LeanMathProofs/Batch14/OrdinalFairAssignment.lean

- L37: `theorem rowSum (x : ℝ) (i : Bool) : probability x i false + probability x i true = 1`
- L40: `theorem columnSum (x : ℝ) (a : Bool) : probability x false a + probability x true a = 1`
- L43: `theorem characterize {t0 t1 : Bool} (A : Assignment t0 t1) : A.x = serial t0 t1`
- L80: `noncomputable def model (t0 t1 : Bool) : Assignment t0 t1`
- L89: `theorem examples : (model false false).x = 1/2 ∧ (model false true).x = 1 ∧ (model true false).x = 0 ∧ (model true true).x = 1/2`

## Batch14 / PecaricRajicFiniteAngular

Source: https://files.ele-math.com/articles/mia-10-44.pdf#page=2

Evidence: Batch14/README.md#L50; LeanMathProofs/Batch14/PecaricRajicFiniteAngular.lean

- L10: `theorem solution {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E] (x:ι→E) (hx:∀ i,x i≠0) (k:ι) : let S`

## Batch14 / ShihabGeometricMidpointJensen

Source: https://files.ele-math.com/articles/jmi-19-73.pdf#page=5

Evidence: Batch14/README.md#L51; LeanMathProofs/Batch14/ShihabGeometricMidpointJensen.lean

- L70: `theorem solution (f:ℝ→ℝ) (hf:∀ x>0,0<f x) (h:∀ x y:ℝ,0<x→0<y→f (Real.sqrt (x*y))≤Real.sqrt (f x*f y)) (n:ℕ) (hn:0<n) (a:ℕ→ℝ) (ha:∀ i,0<a i) : f ((∏ i∈range n,a i)^(1/(n:ℝ))) ≤ (∏ i∈range n,f (a i))^(1/(n:ℝ))`

## Batch14 / ShihabGeometricSecant

Source: https://files.ele-math.com/articles/jmi-19-73.pdf#page=6

Evidence: Batch14/README.md#L52; LeanMathProofs/Batch14/ShihabGeometricSecant.lean

- L49: `theorem solution (f:ℝ→ℝ) (hf:∀ x>0,0<f x) : (GC f ↔ ∀ x u y:ℝ,0<x→x<u→u<y→ (f u/f x)^(1/(Real.log u-Real.log x))≤(f y/f u)^(1/(Real.log y-Real.log u))) ∧ (GC f ↔ ∃ a:ℝ→ℝ,(∀ u>0,0<a u) ∧ ∀ x u:ℝ,0<x→0<u→ (a u)^(Real.log x-Real.log u)≤f x/f u)`

## Batch14 / ZolotarevIdealMetric

Source: https://www.math.stonybrook.edu/Videos/Colloquium/PDFs/20120329-Rachev.pdf#page=32

Evidence: Batch14/README.md#L75; LeanMathProofs/Batch14/ZolotarevIdealMetric.lean

- L26: `theorem translationEquality (D : Ideal Ω s) (x y z : Ω → ℝ) : D.d (x+z) (y+z) = D.d x y`
- L32: `theorem twoSum (D : Ideal Ω s) (x y u v : Ω → ℝ) : D.d (x+u) (y+v) ≤ D.d x y + D.d u v`
- L41: `theorem weightedTwoSum (D : Ideal Ω s) (x y u v : Ω → ℝ) (a b : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) : D.d (a • x+b • u) (a • y+b • v) ≤ |a| ^ s * D.d x y + |b| ^ s * D.d u v`
- L47: `theorem order_le_one (D : Ideal Ω s) (x y : Ω → ℝ) (hne : x ≠ y) : s ≤ 1`
- L61: `noncomputable def model : Ideal Bool 1`
- L89: `theorem concrete : model.d (fun b => if b then 2 else 0) (fun _ => 1) = 1`

## Batch15 / AbramovichGammaJensenRefinement

Source: https://files.ele-math.com/articles/mia-17-82.pdf#page=6

Evidence: Batch15/README.md#L43; LeanMathProofs/Batch15/AbramovichGammaJensenRefinement.lean

- L12: `theorem solution {ι:Type*} [Fintype ι] (v w:ι→ℝ) (φ:ℝ→ℝ) (γ C:ℝ) (hv:∀ i,0≤v i) (hw:∀ i,0≤w i) (hs:∑ i,w i=1) (hγ:0≤γ) (hC:∀ y:ℝ,0≤y→φ y-φ (∑ i,w i*v i)≥C*(y-∑ i,w i*v i)) : let x`

## Batch15 / AbramovichSuperterzaticProduct

Source: https://files.ele-math.com/articles/mia-16-51.pdf#page=5

Evidence: Batch15/README.md#L44; LeanMathProofs/Batch15/AbramovichSuperterzaticProduct.lean

- L10: `theorem solution (b:ℝ) (ψ C:ℝ→ℝ) (hs:∀ x y:ℝ,0≤x→x<b→0≤y→y<b→ ψ y-ψ x-ψ |y-x|≥C x*(y-x)) : ∀ x y:ℝ,0≤x→x<b→0≤y→y<b→ y*ψ y-x*ψ x≥C x*y*(y-x)+ψ x*(y-x)+y*|y-x|⁻¹*(|y-x| *ψ |y-x|)`
- L24: `theorem finite {ι:Type*} [Fintype ι] (b:ℝ) (ψ C:ℝ→ℝ) (hs:∀ x y:ℝ,0≤x→x<b→0≤y→y<b→ ψ y-ψ x-ψ |y-x|≥C x*(y-x)) (v w:ι→ℝ) (hv:∀ i,0≤v i) (hb:∀ i,v i<b) (hw:∀ i,0≤w i) (hws:∑ i,w i=1) (x:ℝ) (hx:0≤x) (hxb:x<b) (hmean:(∑ i,w i*v i)=x) : (∑ i,w i*(C x*v i*(v i-x)+v i*|v i-x|⁻¹*(|v i-x| *ψ |v i-x|))) ≤ (∑ i,w i*(v i*ψ (v i)))-x*ψ x`

## Batch15 / BautistaUltraLogConcaveTwoIndex

Source: https://files.ele-math.com/articles/jmi-19-29.pdf#page=5

Evidence: Batch15/README.md#L45; LeanMathProofs/Batch15/BautistaUltraLogConcaveTwoIndex.lean

- L6: `theorem solution (a:ℕ → ℝ) (A:ℝ) (k l:ℕ) (hk:1 ≤ k) (hkl:k ≤ l) (hA:(l:ℝ) < A) (ha:∀ i,0 ≤ a i) (hhole:∀ i j m:ℕ,i ≤ j → j ≤ m → 0 < a i → 0 < a m → 0 < a j) (hlocal : ∀ (i : ℕ), (1 ≤ i) → ((i : ℝ) < A) → (A-(i:ℝ))/(i+1:ℝ)*(a i)^2 ≥ (A-(i:ℝ)+1)/(i:ℝ)*a (i-1)*a (i+1)) : a k*a l ≥ ((l+1:ℝ)*(A-(k:ℝ)+1))/((k:ℝ)*(A-(l:ℝ)))*a (k-1)*a (l+1)`

## Batch15 / DragomirQuasilinearity

Source: https://doi.org/10.1186/1029-242X-2012-276

Evidence: Batch15/README.md#L46; LeanMathProofs/Batch15/DragomirQuasilinearity.lean

- L53: `theorem solution {E:Type*} [Add E] (S:Set E) (h v:E→ℝ) (φ:ℝ→ℝ) (hS:∀ x∈S,∀ y∈S,x+y∈S) (hv:∀ x∈S,0<v x) (ha:∀ x∈S,∀ y∈S,v (x+y)=v x+v y) (hn:∀ x∈S,0≤h x) : (Super S h → ConcaveOn ℝ (Ici 0) φ → MonotoneOn φ (Ici 0) → Super S (eta h v φ)) ∧ (Sub S h → ConvexOn ℝ (Ici 0) φ → MonotoneOn φ (Ici 0) → Sub S (eta h v φ)) ∧ (Super S h → ConvexOn ℝ (Ici 0) φ → AntitoneOn φ (Ici 0) → Sub S (eta h v φ)) ∧ (Sub S h → ConcaveOn ℝ (Ici 0) φ → AntitoneOn φ (Ici 0) → Super S (eta h v φ))`

## Batch15 / FuruichiYoungGapOrder

Source: https://doi.org/10.3390/e23050514

Evidence: Batch15/README.md#L47; LeanMathProofs/Batch15/FuruichiYoungGapOrder.lean

- L67: `theorem solution (a b p:ℝ) (ha:0<a) (hb:0<b) (hp:0≤p) (hp':p≤1) : ((1/2≤p∧b≤a ∨ p≤1/2∧a≤b) → d (1-p) a b≤d p a b) ∧ ((p≤1/2∧b≤a ∨ 1/2≤p∧a≤b) → d p a b≤d (1-p) a b)`

## Batch15 / FuruichiYoungGapPowerBounds

Source: https://doi.org/10.3390/e23050514

Evidence: Batch15/README.md#L48; LeanMathProofs/Batch15/FuruichiYoungGapPowerBounds.lean

- L90: `theorem solution (a b p:ℝ) (hb:0<b) (hab:b≤a) (hp:0<p) (hp':p≤1) : p*(a-b)*(a^(1-p)-b^(1-p))/(2*a^(1-p))≤p*a+(1-p)*b-a^p*b^(1-p) ∧ p*a+(1-p)*b-a^p*b^(1-p)≤p*(a-b)*(a^(1-p)-b^(1-p))/a^(1-p)`

## Batch15 / HorvathCoordinateCoarsening

Source: https://files.ele-math.com/articles/jmi-18-17.pdf#page=25

Evidence: Batch15/README.md#L49; LeanMathProofs/Batch15/HorvathCoordinateCoarsening.lean

- L53: `theorem solution {ι κ α β:Type*} [Fintype ι] [Fintype κ] [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] (f:ℝ→ℝ→ℝ) (hf1:∀ y>0,ConvexOn ℝ (Set.Ioi 0) (fun x=>f x y)) (hf2:∀ x>0,ConvexOn ℝ (Set.Ioi 0) (f x)) (p q:ι→ℝ) (r s:κ→ℝ) (hp:∀ i,0<p i) (hq:∀ i,0<q i) (hr:∀ j,0<r j) (hs:∀ j,0<s j) (g:ι→α) (h:κ→β) (hg:Function.Surjective g) (hh:Function.Surjective h) : divergence f (coarse g p) (coarse g q) (coarse h r) (coarse h s)≤divergence f p q r s`

## Batch15 / HorvathCoordinatePerspective

Source: https://files.ele-math.com/articles/jmi-18-17.pdf#page=24

Evidence: Batch15/README.md#L50; LeanMathProofs/Batch15/HorvathCoordinatePerspective.lean

- L46: `theorem solution {ι κ:Type*} [Fintype ι] [Fintype κ] (f:ℝ→ℝ→ℝ) (hf:CC f) (p q:ι→ℝ) (r s:κ→ℝ) (hp:∀ i,0<p i) (_hq:∀ i,0<q i) (hr:∀ j,0<r j) (_hs:∀ j,0<s j) : CC (perspective f) ∧ divergence (perspective f) q p s r=divergence f p q r s`

## Batch15 / RenConvexSecantRatio

Source: https://files.ele-math.com/articles/jmi-20-69.pdf#page=6

Evidence: Batch15/README.md#L51; LeanMathProofs/Batch15/RenConvexSecantRatio.lean

- L8: `theorem solution (J:Set ℝ) (φ:ℝ→ℝ) (hc:ConvexOn ℝ J φ) (hm:StrictMonoOn φ J) (x y z w α:ℝ) (hx:x∈J) (hy:y∈J) (hz:z∈J) (hw:w∈J) (hxy:y<x) (hwz:w<z) (hyw:y≤w) (hxz:x≤z) (_hα:0≤α) (hlen:(x-y)/(z-w)≤α) : (φ x-φ y)/(φ z-φ w)≤α`

## Batch15 / RenConvexTransformMidpointGap

Source: https://files.ele-math.com/articles/jmi-20-69.pdf#page=5

Evidence: Batch15/README.md#L52; LeanMathProofs/Batch15/RenConvexTransformMidpointGap.lean

- L91: `theorem solution (I:Set ℝ) (f φ:ℝ→ℝ) (hf:ConvexOn ℝ I f) (hn:∀ z∈I,0≤f z) (hc:ConvexOn ℝ univ φ) (hm:Monotone φ) (x y:ℝ) (hx:x∈I) (hy:y∈I) (t:ℝ) (ht:0≤t) (ht':t≤1) : let r`

## Batch15 / SpecialAlmostCleanRing

Source: https://arxiv.org/pdf/1305.2115#page=9

Evidence: Batch15/README.md#L80; LeanMathProofs/Batch15/SpecialAlmostCleanRing.lean

- L22: `theorem rickart_iff (R : Type*) [CommRing R] : Rickart R ↔ Laws R`
- L73: `theorem domainModel (R : Type*) [CommRing R] [IsDomain R] : Laws R`
- L85: `theorem integersNotClean : ¬ Clean ℤ`
- L96: `theorem concreteModel : Laws ℤ ∧ ¬ Clean ℤ`

## Batch16 / AdamekFConvexJensen

Source: https://files.ele-math.com/articles/mia-22-93.pdf#page=5

Evidence: Batch16/README.md#L43; LeanMathProofs/Batch16/AdamekFConvexJensen.lean

- L14: `theorem support {I:Set ℝ} (hI:IsOpen I) (f F:ℝ→ℝ) (h:FC I f F) (hd:DifferentiableOn ℝ f I) {x y:ℝ} (hx:x∈I) (hy:y∈I) : f x+deriv f x*(y-x)+Fhat F (y-x) ≤ f y`
- L55: `theorem solution {ι:Type*} (s:Finset ι) (I:Set ℝ) (hI:IsOpen I) (hC:Convex ℝ I) (f F:ℝ→ℝ) (h:FC I f F) (hd:DifferentiableOn ℝ f I) (w x:ι→ℝ) (hw:∀ i∈s,0≤w i) (hs:∑ i∈s,w i=1) (hx:∀ i∈s,x i∈I) : f (∑ i∈s,w i*x i)≤(∑ i∈s,w i*f (x i))-(∑ i∈s,w i*Fhat F (x i-(∑ j∈s,w j*x j)))`

## Batch16 / JanousHeronianThreshold

Source: https://files.ele-math.com/articles/mia-04-35.pdf#page=2

Evidence: Batch16/README.md#L44; LeanMathProofs/Batch16/JanousHeronianThreshold.lean

- L7: `theorem solution (w:ℝ) (hw:0<w) : (w<2 → (4:ℝ)^(w+2)<(w+2)^4) ∧ (2<w → (w+2)^4<(4:ℝ)^(w+2))`

## Batch16 / MarinescuHomogeneousSection

Source: https://files.ele-math.com/articles/jmi-07-14.pdf#page=3

Evidence: Batch16/README.md#L45; LeanMathProofs/Batch16/MarinescuHomogeneousSection.lean

- L10: `theorem solution {ι:Type*} (f:(ι→ℝ)→ℝ) (hom:∀ (t:ℝ) (x:ι→ℝ), 0<t→Pos x→f (t • x)=t*f x) (k:ι) : (∀ x y,Pos x→Pos y→f (x+y)≤f x+f y) ↔ ConvexOn ℝ {x:ι→ℝ|Pos x ∧ x k=1} f`

## Batch16 / SababhehRadicalExponentMonotonic

Source: https://files.ele-math.com/articles/jmi-17-24.pdf#page=4

Evidence: Batch16/README.md#L46; LeanMathProofs/Batch16/SababhehRadicalExponentMonotonic.lean

- L8: `theorem solution (x t p q:ℝ) (hx:0<x) (ht:0≤t) (ht':t≤1) (hp:1≤p) (hpq:p≤q) : ((1-t)*x+t)^q/((1-t)*x^q+t) ≤ ((1-t)*x+t)^p/((1-t)*x^p+t)`

## Batch16 / SababhehRadicalExtrapolation

Source: https://files.ele-math.com/articles/jmi-17-24.pdf#page=7

Evidence: Batch16/README.md#L47; LeanMathProofs/Batch16/SababhehRadicalExtrapolation.lean

- L47: `theorem solution (f:ℝ→ℝ) (hf:ConvexOn ℝ (Ici 0) (fun x=>f (Real.sqrt x))) (h0:f 0=0) (a b t:ℝ) (ha:0≤a) (hb:0≤b) (hx:0≤(1+t)*a-t*b) : (0≤t → (1+t)*f a-t*f b+(1+t)*f (Real.sqrt t*|a-b|)≤f ((1+t)*a-t*b)) ∧ (t≤ -1 → (1+t)*f a-t*f b-t*f (Real.sqrt (-(1+t))*|a-b|)≤f ((1+t)*a-t*b))`

## Batch16 / SababhehRadicalMidpointCorrection

Source: https://files.ele-math.com/articles/jmi-17-24.pdf#page=3

Evidence: Batch16/README.md#L48; LeanMathProofs/Batch16/SababhehRadicalMidpointCorrection.lean

- L47: `theorem solution (f:ℝ→ℝ) (hf:ConvexOn ℝ (Ici 0) (fun x=>f (Real.sqrt x))) (h0:f 0=0) (a b t:ℝ) (ha:0≤a) (hb:0≤b) (ht:0≤t) (ht':t≤1) : let r`

## Batch16 / SababhehRadicalRatio

Source: https://files.ele-math.com/articles/jmi-17-24.pdf#page=6

Evidence: Batch16/README.md#L49; LeanMathProofs/Batch16/SababhehRadicalRatio.lean

- L8: `theorem solution (f:ℝ→ℝ) (p a b t:ℝ) (hp:1≤p) (hf:ConvexOn ℝ (Ici 0) (fun x=>f (x^(1/p)))) (h0:f 0=0) (ha:0<a) (hb:0<b) (ht:0≤t) (ht':t≤1) : f ((1-t)*a+t*b) ≤ (((1-t)*a+t*b)^p / ((1-t)*a^p+t*b^p))*((1-t)*f a+t*f b)`

## Batch16 / SababhehRadicalReverseRatio

Source: https://files.ele-math.com/articles/jmi-17-24.pdf#page=8

Evidence: Batch16/README.md#L50; LeanMathProofs/Batch16/SababhehRadicalReverseRatio.lean

- L41: `theorem solution (f:ℝ→ℝ) (hf:ConvexOn ℝ (Ici 0) (fun x=>f (Real.sqrt x))) (h0:f 0=0) (a b t:ℝ) (H:(0<a∧a<b∧1<t)∨(0<b∧b<a∧t<0)) : (1-t)*f a+t*f b≤((1-t)*a^2+t*b^2)/((1-t)*a+t*b)^2*f ((1-t)*a+t*b)`

## Batch16 / SababhehRadicalSuperadditive

Source: https://files.ele-math.com/articles/jmi-17-24.pdf#page=6

Evidence: Batch16/README.md#L51; LeanMathProofs/Batch16/SababhehRadicalSuperadditive.lean

- L9: `theorem solution (f:ℝ→ℝ) (hf:ConvexOn ℝ (Ici 0) (fun x=>f (Real.sqrt x))) (h0:f 0=0) (a b:ℝ) (ha:0<a) (hb:0<b) : f a+f b≤(a^2+b^2)/(a+b)^2*f (a+b)`

## Batch16 / YangZhangKantorovichGap

Source: https://files.ele-math.com/articles/jmi-18-28.pdf#page=3

Evidence: Batch16/README.md#L52; LeanMathProofs/Batch16/YangZhangKantorovichGap.lean

- L8: `theorem solution (a b u v:ℝ) (ha:0<a) (hb:0<b) (hab:a≠b) (hu:0<u) (huv:u≤v) (hv:v<1/2) : u/v ≤ G a b u / G a b v`

## Batch17 / AminiGeometricConstant

Source: https://files.ele-math.com/articles/mia-21-21.pdf#page=7

Evidence: Batch17/analysis-sources.md#L7; LeanMathProofs/Batch17/AminiGeometricConstant.lean

- L24: `theorem solution (F:ℝ→ℝ→ℝ) (σ:ℝ) (hσ:0<σ) (hglb:IsGLB (scaleSet F) σ) (hunit:∃ u:E,‖u‖=1) : IsLUB (ratios (E`

## Batch17 / AminiThetaAngular

Source: https://files.ele-math.com/articles/mia-21-21.pdf#page=3 ; https://doi.org/10.7153/mia-2018-21-21

Evidence: Batch17/analysis-sources.md#L5; LeanMathProofs/Batch17/AminiThetaAngular.lean

- L33: `theorem solution {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (θ:ℝ→ℝ) (hp:∀ r>0,0<θ r) (hm:MonotoneOn θ (Set.Ioi 0)) (hr:MonotoneOn (fun r=>r/θ r) (Set.Ioi 0)) (x y:E) (hx:x≠0) (hy:y≠0) : ‖(θ ‖x‖)⁻¹ • x-(θ ‖y‖)⁻¹ • y‖≤2*‖x-y‖/(θ ‖x‖+θ ‖y‖)`

## Batch17 / BalancedTernaryDesign

Source: https://kunklet.people.charleston.edu/section.pdf

Evidence: Batch17/axiom-studies-sources.md#L77; LeanMathProofs/Batch17/BalancedTernaryDesign.lean

- L22: `theorem incidence_equation {M : P→B→ℕ} {r1 r2 R K lam : ℕ} (h : IsBTD M r1 r2 R K lam) : Fintype.card P*R = Fintype.card B*K`
- L29: `theorem gram_row_sum {M : P→B→ℕ} {r1 r2 R K lam : ℕ} (h : IsBTD M r1 r2 R K lam) (p : P) : (∑ b, M p b * M p b) + (Fintype.card P-1)*lam = R*K`
- L50: `theorem model_btd : IsBTD model 2 2 6 3 4`

## Batch17 / BangJensenLocallySemicomplete

Source: https://doi.org/10.1002/jgt.3190140310 ; https://portal.findresearcher.sdu.dk/en/publications/locally-semicomplete-digraphs-a-generalization-of-tournaments/

Evidence: Batch17/axiom-studies-sources.md#L71; LeanMathProofs/Batch17/BangJensenLocallySemicomplete.lean

- L13: `theorem claw_free {V : Type*} {A : V→V→Prop} (h : IsLocal A) (x a b c : V) (hab : a≠b) (hac : a≠c) (hbc : b≠c) (ha : joined A x a) (hb : joined A x b) (hc : joined A x c) : joined A a b ∨ joined A a c ∨ joined A b c`
- L26: `theorem reverse {V : Type*} {A : V→V→Prop} (h : IsLocal A) : IsLocal (fun x y => A y x)`
- L35: `theorem cycle_model : IsLocal cycle`
- L39: `theorem not_semicomplete : ¬ joined cycle 0 2`
- L40: `theorem not_quasitransitive : cycle 0 1 ∧ cycle 1 2 ∧ ¬ joined cycle 0 2`

## Batch17 / DirectedTripleSystem

Source: https://www.sciencedirect.com/science/article/pii/S0012365X08004159

Evidence: Batch17/axiom-studies-sources.md#L74; LeanMathProofs/Batch17/DirectedTripleSystem.lean

- L20: `theorem no_two_directions {P} (t : Triple P) (hd : distinct t) (x y : P) (h : covers t x y) : ¬ covers t y x`
- L28: `theorem exactly_two_unordered {P} {T : Triple P→Prop} (D : IsDTS T) (x y : P) (hn : x≠y) : ∃ t u : Triple P, t≠u ∧ T t ∧ T u ∧ ∀ w, (T w ∧ (covers w x y ∨ covers w y x)) ↔ w=t ∨ w=u`
- L52: `theorem model_dts : IsDTS model`

## Batch17 / NiSkewHilbertMaximum

Source: https://files.ele-math.com/articles/mia-28-22.pdf#page=4 ; https://doi.org/10.7153/mia-2025-28-22

Evidence: Batch17/analysis-sources.md#L9; LeanMathProofs/Batch17/NiSkewHilbertMaximum.lean

- L15: `theorem solution (a b:ℝ) (ha:0<a) (hb:0<b) (h:∃ x y:E,‖x‖=1 ∧ ‖y‖=1 ∧ inner (𝕜`

## Batch17 / NiSkewJamesComparison

Source: https://files.ele-math.com/articles/mia-28-22.pdf#page=6

Evidence: Batch17/analysis-sources.md#L11; LeanMathProofs/Batch17/NiSkewJamesComparison.lean

- L40: `theorem solution (a b J A:ℝ) (ha:0<a) (hb:0<b) (hJ:IsLUB (jamesValues (E`

## Batch17 / NiSkewScaleComparison

Source: https://files.ele-math.com/articles/mia-28-22.pdf#page=10

Evidence: Batch17/analysis-sources.md#L13; LeanMathProofs/Batch17/NiSkewScaleComparison.lean

- L60: `theorem solution (a b A A2:ℝ) (ha:0<a) (hb:0<b) (hA:IsLUB (values (E`

## Batch17 / NikolovaCrossPolyaSzego

Source: https://files.ele-math.com/articles/jmi-12-24.pdf#page=7

Evidence: Batch17/analysis-sources.md#L21; LeanMathProofs/Batch17/NikolovaCrossPolyaSzego.lean

- L9: `theorem solution (A B:S→ₗ[ℝ]ℝ) (hA:Positive S A) (hB:Positive S B) (f2 g2 pp qq pf1 pf2 qg1 qg2:S) (f g p1 p2 q1 q2:ι→ℝ) (h:∀ i,0<p1 i∧p1 i≤f i∧f i≤p2 i∧0<q1 i∧q1 i≤g i∧g i≤q2 i) (hf:∀ i,f2.val i=f i^2) (hg:∀ i,g2.val i=g i^2) (hpp:∀ i,pp.val i=p1 i*p2 i) (hqq:∀ i,qq.val i=q1 i*q2 i) (hp1:∀ i,pf1.val i=p1 i*f i) (hp2:∀ i,pf2.val i=p2 i*f i) (hq1:∀ i,qg1.val i=q1 i*g i) (hq2:∀ i,qg2.val i=q2 i*g i) : A f2*B qq*B g2*A pp≤(A pf1*B qg1+A pf2*B qg2)^2/4`
- L38: `theorem constant_bounds (A B:S→ₗ[ℝ]ℝ) (hA:Positive S A) (hB:Positive S B) (one f g f2 g2:S) (m M n N:ℝ) (h:∀ i,m≤f.val i∧f.val i≤M∧n≤g.val i∧g.val i≤N) (hm:0<m) (hn:0<n) (h1:∀ i,one.val i=1) (hf:∀ i,f2.val i=f.val i^2) (hg:∀ i,g2.val i=g.val i^2) : A f2*B one*B g2*A one≤(m*n+M*N)^2/(4*m*n*M*N)*(A f)^2*(B g)^2`

## Batch17 / NikolovaCrossYoungRatio

Source: https://files.ele-math.com/articles/jmi-12-24.pdf#page=8

Evidence: Batch17/analysis-sources.md#L23; LeanMathProofs/Batch17/NikolovaCrossYoungRatio.lean

- L54: `theorem solution (A B:S→ₗ[ℝ]ℝ) (hA:∀ x:S,(∀ i,0≤x.val i)→0≤A x) (hB:∀ x:S,(∀ i,0≤x.val i)→0≤B x) (one f g U V:S) (m M p q:ℝ) (hm:0<m) (hM:0<M) (hpq:p.HolderConjugate q) (h:∀ i,0<f.val i∧0<g.val i∧m≤f.val i/g.val i∧f.val i/g.val i≤M) (h1:∀ i,one.val i=1) (hU:∀ i,U.val i=f.val i^p+g.val i^p) (hV:∀ i,V.val i=f.val i^q+g.val i^q) : A f*B g≤(2:ℝ)^(p-1)*M^p/(p*(M+1)^p)*A U*B one+ (2:ℝ)^(q-1)/(q*(m+1)^q)*B V*A one`

## Batch17 / NikolovaTwoFunctionalCauchy

Source: https://files.ele-math.com/articles/jmi-12-24.pdf#page=2 ; https://doi.org/10.7153/jmi-2018-12-24

Evidence: Batch17/analysis-sources.md#L17; LeanMathProofs/Batch17/NikolovaTwoFunctionalCauchy.lean

- L9: `theorem solution (A B:S→ₗ[ℝ]ℝ) (hA:∀ x:S,(∀ i,0≤x.val i)→0≤A x) (hB:∀ x:S,(∀ i,0≤x.val i)→0≤B x) (f g f2 g2 fg:S) (hf:∀ i,f2.val i=f.val i^2) (hg:∀ i,g2.val i=g.val i^2) (hfg:∀ i,fg.val i=f.val i*g.val i) : 2*A fg*B fg≤A f2*B g2+A g2*B f2`

## Batch17 / NikolovaVariablePolyaSzego

Source: https://files.ele-math.com/articles/jmi-12-24.pdf#page=4

Evidence: Batch17/analysis-sources.md#L19; LeanMathProofs/Batch17/NikolovaVariablePolyaSzego.lean

- L10: `theorem solution (A B:S→ₗ[ℝ]ℝ) (hA:∀ x:S,(∀ i,0≤x.val i)→0≤A x) (hB:∀ x:S,(∀ i,0≤x.val i)→0≤B x) (one U V W:S) (f g p1 p2 q1 q2:ι→ℝ) (h:∀ i,0<p1 i∧p1 i≤f i∧f i≤p2 i∧0<q1 i∧q1 i≤g i∧g i≤q2 i) (h1:∀ i,one.val i=1) (hU:∀ i,U.val i=q1 i*q2 i*f i^2) (hV:∀ i,V.val i=p1 i*p2 i*g i^2) (hW:∀ i,W.val i=(p1 i*q1 i+p2 i*q2 i)*f i*g i) : (B one*A U+A one*B U)*(A one*B V+B one*A V)≤(B one*A W+A one*B W)^2/4 ∧ A one*B one*(A U+A V)*(B U+B V)≤(B one*A W+A one*B W)^2/4 ∧ A one*B one*Real.sqrt (A U*A V*B U*B V)≤(B one*A W+A one*B W)^2/16 ∧ A U*A V≤(A W)^2/4`

## Batch17 / PrazmowskiSemiform

Source: https://doi.org/10.1007/s00022-019-0494-y ; https://arxiv.org/abs/1203.2662

Evidence: Batch17/axiom-studies-sources.md#L80; LeanMathProofs/Batch17/PrazmowskiSemiform.lean

- L37: `theorem atlas_linear_rep (D : Atlas K W) (x y : W) : D.delta x y = atlasLinear D (x-y)`
- L56: `theorem line_collinear (S : Semiform (K`
- L88: `def ratSemiform : Semiform (K`
- L98: `theorem model_nonzero : rho ratSemiform (0,(1,0)) (0,(0,1))=1`
- L99: `theorem model_not_bilinear : rho ratSemiform (1,(0,0)) 0= -1`

## Batch17 / SametFourthDifferenceHH

Source: https://files.ele-math.com/articles/jmi-19-24.pdf#page=4 ; https://doi.org/10.7153/jmi-2025-19-24

Evidence: Batch17/analysis-sources.md#L15; LeanMathProofs/Batch17/SametFourthDifferenceHH.lean

- L27: `theorem solution (m:ℕ) (hm:1≤m) (a:ℕ→ℝ) (h:∀ i<m,d4 a i≤0): (∑ i∈range (m+4),a i)/(m+4:ℝ)≤(a 0+a (m+3))/2- ((m+3:ℝ)/12)*((a (m+3)-a (m+2))-(a 1-a 0))`

## Batch01 / CJMO2025J1

Source: https://cms.math.ca/wp-content/uploads/2025/03/CJMO2025-problems.pdf

Evidence: SOURCES.md#L52; LeanMathProofs/CJMO2025J1.lean

- L29: `theorem cjmo_2025_j1 (a d : ℤ) (hd : d ≠ 0) (h : ∃ m : ℕ, a+(m:ℤ)*d=1) : {x : ℤ | (∃ n : ℕ, x=a+(n:ℤ)*d) ∧ (∃ z : ℤ, x=z^3)}.Infinite`

## Batch01 / COMC2000A2

Source: https://www2.cms.math.ca/Competitions/COMC/examarchive/comc2000-exam-en.pdf#page=2

Evidence: README.md#L55; LeanMathProofs/COMC2000A2.lean

- L63: `theorem answer (n : ℕ) : partialSum n = 180 ↔ n = 40`
- L26: `theorem partialSum_eq_sum (n : ℕ) : partialSum n = ∑ i ∈ Finset.range n, term i`

## Batch01 / COMC2018C1

Source: https://www2.cms.math.ca/Competitions/COMC/examarchive/comc2018-official-solutions-en.pdf#page=9

Evidence: README.md#L56; LeanMathProofs/COMC2018C1.lean

- L55: `theorem part_a : pent 15 = 330`
- L57: `theorem part_b : pyramid 15 = 15 * 120 ∧ ∀ k, pyramid 15 = 15*k → k = 120`
- L68: `theorem part_c (n : ℕ) (_hn : 2 ≤ n) : Nonempty ((Σ i : Fin n, Fin (pent (i.val+1))) ≃ (Fin n × Fin (tri n)))`

## Batch01 / CSMC2025B3

Source: https://cemc.uwaterloo.ca/sites/default/files/documents/2026/2025CSMC.html

Evidence: README.md#L58; LeanMathProofs/CSMC2025B3.lean

- L32: `theorem complement_equiv (b c : ℕ → ℝ) : Complement b c ↔ (c 0 = 1 ∧ ∀ n, c (n+1) = ∑ i ∈ Finset.range (n+1), b i * c (n-i))`
- L52: `theorem part_a (b c : ℕ → ℝ) (hc : Complement b c) (hb : ∀ n, b n = (2:ℝ)^n) : c 1 = 1 ∧ c 2 = 3 ∧ c 3 = 9`
- L85: `theorem part_b (b c : ℕ → ℝ) (hc : Complement b c) (hg : ∃ r : ℝ, r ≠ 0 ∧ ∀ n, b (n+1) = r*b n) : ∃ t : ℝ, ∀ n : ℕ, 2 ≤ n → c n = t*c (n-1)`
- L135: `theorem part_c (b c : ℕ → ℝ) (hc : Complement b c) (ha : ∃ d : ℝ, ∀ n, b (n+1) = b n+d) (h25 : c 2024 = 3) (h26 : c 2025 = 0) (h27 : c 2026 = -3) (h28 : c 2027 = 3) : b 2024 = -6075`

## Batch01 / Euclid2024Q5b

Source: https://cemc.uwaterloo.ca/sites/default/files/documents/2024/2024EuclidContest.html

Evidence: README.md#L59; LeanMathProofs/Euclid2024Q5b.lean

- L21: `theorem max_gap (t x y : ℝ) (hxy : x < y) (hx : rootOf t x) (hy : rootOf t y) : y-x ≤ 6 ∧ (y-x=6 ↔ t=3)`
- L48: `theorem max_gap_attained : ∃ x y : ℝ, x < y ∧ rootOf 3 x ∧ rootOf 3 y ∧ y-x=6`

## Batch01 / Euclid2026Q5b

Source: https://cemc.uwaterloo.ca/sites/default/files/documents/2026/2026EuclidContest.html

Evidence: README.md#L60; LeanMathProofs/Euclid2026Q5b.lean

- L23: `theorem square_area (a b h : ℝ) (cfg : SquareConfig a b h) : h^2 = 24 - 8 * Real.sqrt 5`
- L41: `theorem square_exists : ∃ a b h : ℝ, SquareConfig a b h`
- L54: `theorem square_area_radical (a b h : ℝ) (cfg : SquareConfig a b h) : h^2 = 24 - Real.sqrt 320`

## Batch01 / Euclid2026Q8a

Source: https://cemc.uwaterloo.ca/sites/default/files/documents/2026/2026EuclidContest.html

Evidence: README.md#L61; LeanMathProofs/Euclid2026Q8a.lean

- L28: `theorem tangent_circle_area (ax ay cx cy ux uy t : ℝ) (hA : normSq ax ay = 4) (hU : normSq ux uy = 4) (hC : 4 < normSq cx cy) (hT : dot ax ay (cx - ax) (cy - ay) = 0) (_ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hux : ux = (1-t)*(-ax) + t*cx) (huy : uy = (1-t)*(-ay) + t*cy) (hRatio : normSq (ux+ax) (uy+ay) = 4 * normSq (cx-ux) (cy-uy)) : triArea cx cy ux uy (-ux) (-uy) = 4 * Real.sqrt 2 / 3`
- L101: `theorem tangent_config_exists : ∃ ax ay cx cy ux uy t : ℝ, normSq ax ay = 4 ∧ normSq ux uy = 4 ∧ 4 < normSq cx cy ∧ dot ax ay (cx-ax) (cy-ay) = 0 ∧ 0 ≤ t ∧ t ≤ 1 ∧ ux = (1-t)*(-ax) + t*cx ∧ uy = (1-t)*(-ay) + t*cy ∧ normSq (ux+ax) (uy+ay) = 4 * normSq (cx-ux) (cy-uy)`

## Batch01 / Euclid2026Q9b

Source: https://cemc.uwaterloo.ca/sites/default/files/documents/2026/2026EuclidContest.html

Evidence: README.md#L62; LeanMathProofs/Euclid2026Q9b.lean

- L60: `theorem at_most_two_congruence_classes (A P : ℝ) (hP : 0 < P) (X Y Z : Shape) (hAX : X.area = A) (hAY : Y.area = A) (hAZ : Z.area = A) (hPX : X.perimeter = P) (hPY : Y.perimeter = P) (hPZ : Z.perimeter = P) : Congruent X Y ∨ Congruent Y Z ∨ Congruent X Z`

## Batch01 / MR2026S728

Source: https://www.awesomemath.org/wp-pdf-files/math-reflections/mr-2026-02/mr_2_2026_problems.pdf

Evidence: SOURCES.md#L73; LeanMathProofs/MR2026S728.lean

- L52: `theorem math_reflections_2026_s728 (p q r : ℕ) (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpm : p % r = 1) (hqm : q % r = 1) (hgap : (p:ℤ)^3-(q:ℤ)^3 > 3*(p:ℤ)*(q:ℤ)*(r:ℤ)+(r:ℤ)^3) : 2*(3*(p:ℤ)*(q:ℤ)*(r:ℤ)+4*(r:ℤ)^3) ≤ (p:ℤ)^3-(q:ℤ)^3`

## Batch01 / NRICHRationalCycle

Source: https://nrich.maths.org/problems/and-so-and-and

Evidence: README.md#L57; LeanMathProofs/NRICHRationalCycle.lean

- L60: `theorem f_defined (x : ℝ) (hx0 : x ≠ 0) (hx1 : x ≠ 1) (n : ℕ) : f x n ≠ 0 ∧ f x n ≠ 1`
- L68: `theorem cycle (x : ℝ) (hx0 : x ≠ 0) (hx1 : x ≠ 1) (n : ℕ) : f x (n+3) = f x n`
- L80: `theorem answer : f 2000 2000 = 2000`

## Batch01 / SwissMO2025N1

Source: https://mathematical.olympiad.ch/fileadmin/user_upload/Archiv/Intranet/Olympiads/Mathematics/deploy/exams/2025/SecondRound/Exam/englishSecondRound2025.pdf ; https://imosuisse.github.io/exams/second-round-2025/

Evidence: SOURCES.md#L66; LeanMathProofs/SwissMO2025N1.lean

- L19: `theorem swiss_mo_2025_n1 : (∀ a b : ℕ, 0<a → 0<b → ∃ k : ℕ, 0<k ∧ Nat.gcd (a+b) (a*b) = Nat.gcd a b*k) ∧ (∀ k : ℕ, 0<k → ∃ a b : ℕ, 0<a ∧ 0<b ∧ Nat.gcd (a+b) (a*b) = Nat.gcd a b*k)`

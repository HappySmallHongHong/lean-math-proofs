# Batch 01: independent prior-public-Lean-formalization recheck

Audit date: 2026-12-26. Scope: original 20 modules in the local `lean-math-proofs/LeanMathProofs` directory and accompanying `SOURCES.md`. This is a bounded, independent prior-art review, not a certification of worldwide first formalization or originality of the mathematics. No remote files were edited.

## Decision

- **One exact prior public Lean statement: Austrian2023PreliminaryP1** (inequality portion). Exclude it from the new-formalization count; preserve the compiled contribution as a learning/reproof record with attribution. Public dataset examples are incomplete statements with `sorry`, not confirmed complete prior proofs. The current module also treats equality and infinitely many equality cases, absent in the matched statements. Under the strict criterion of no prior public Lean statement, the module is nevertheless excluded.
- **Nineteen modules: no exact prior match located in the bounded search.** Four contain related results or similar expressions requiring caution, as detailed below. This is not proof that no earlier public or private formalization exists.

### Exact evidence

Canonical InternLM Lean Workbook immutable snapshot, [lean_workbook.json](https://huggingface.co/datasets/internlm/Lean-Workbook/blob/4db66c03298bb5a20b5b1e1923d8f42051a4851f/lean_workbook.json), originally published in 2024, contains:

- `lean_workbook_38079`, zero-based JSON array row 38079:
```lean
theorem lean_workbook_38079 (a b c d : ℝ)
    (ha : 0 < a ∧ a < 1) (hb : 0 < b ∧ b < 1)
    (hc : 0 < c ∧ c < 1) (hd : 0 < d ∧ d < 1)
    (habc : a + b + c + d = 2):
    √((1 - a) * (1 - b) * (1 - c) * (1 - d)) ≤
      (a * c + b * d) / 2 := by sorry
```
- `lean_workbook_plus_75560`, zero-based row 132881: equivalent hypothesis split into individual inequalities, same conclusion, also `by sorry`. Both have empty stored proof arrays.

The exact inequality and domain of the current Austrian 2023 preliminary problem 1 had therefore already been stated in Lean. Equality characterization and infinitely many equality instances in the current module are extra contributions, not enough to treat the whole problem as never previously formalized. Exact-ID web queries `"lean_workbook_38079" Lean proof`, `"lean_workbook_plus_75560" Lean proof`, `site:github.com "lean_workbook_38079"`, `site:huggingface.co "lean_workbook_38079"` did not locate completed proof code. Hugging Face viewer searches for `Goedel-LM/Lean-workbook-proofs` returned no exact ID matches; the secondary `banach1729/goedel-workbook-lean427` viewer returned HTTP 501, and a GitHub tree request for `mike1729/goedel-workbook-lean427` returned HTTP 403. Consequently no completed prior proof is asserted or ruled out.

## Scope and reproducibility

1. [Mathlib v4.19.0](https://github.com/leanprover-community/mathlib4/tree/c44e0c8ee63ca166450922a373c7409c5d26b00b): searched local `Mathlib`, `Archive`, `Counterexamples` for contest labels, distinctive statements and formulas; reviewed related modular-group results.
2. [miniF2F](https://github.com/google-deepmind/miniF2F/tree/f0a20e14c1eeccd859d51bb4c2b3ee487889c303): searched 501 extracted theorem blocks.
3. [ProofNet](https://github.com/zhangir-azerbayev/ProofNet/tree/509ad79710ed4f46ff5c282ed5640c1aa9ac3f30): searched 371 validation/test entries.
4. [Lean Workbook full canonical JSON](https://huggingface.co/datasets/internlm/Lean-Workbook/blob/4db66c03298bb5a20b5b1e1923d8f42051a4851f/lean_workbook.json): 140,214 total records (57,321 original, 82,893 plus); local file SHA256 `577430f83caf094f1d9b99c9a3d18d92130fa21e74939d1b528b39c1927a7b0c`. Searched natural-language statement, formal statement and answer together, lowercasing and eliminating whitespace; used natural-language, TeX and Lean expressions where applicable. This is the full snapshot, not only a small search subset.
5. [Compfiles](https://github.com/dwrensha/compfiles/tree/3bea83daec5469bae39cb4db5e2b2143347548c2): 653 contest source files, 683 total Lean files including infrastructure; scanned contest titles and distinctive content. MiniF2F, ProofNet and Compfiles contained no exact match to the current statements.
6. Public web search for the 20 GitHub-indexed exact problem queries listed below. Empty/unrelated search results are **not** proof of negative existence, nor a complete GitHub code-search index.

## Per-module results and query fingerprints

The following are the principal mathematical search strings, with punctuation/spacing variants used in the corpus search. The public search column was prefixed by `site:github.com`. “No exact” refers to the bounded corpus and web searches only.

| Module | Mathematical fingerprints | Indexed public query | Result |
|---|---|---|---|
| Austrian2023PreliminaryP1 | sqrt, 1-a,1-b,1-c,1-d, a*c+b*d / ac+bd | "Austrian" "2023" "Greilhuber" Lean | EXCLUDE: two exact prior Lean statements above |
| Austrian2024FinalP1 | (x+y)^2, (1-x*y)^2 / (1-xy)^2 | "Austrian" "2024" "Janous" Lean | No exact |
| Austrian2024JuniorRegionalP1 | (x+1)/y,(y+1)/x; a,b and TeX variants | "Austrian" "2024" "Czakler" Lean junior | No exact; two related Workbook results |
| Austrian2025PreliminaryP1 | a/(b-c)^2,b/(c-a)^2,c/(a-b)^2; TeX variants | "Austrian" "2025" "Czakler" Lean inequality | No exact; related cyclic inequalities |
| Austrian2026RegionalP1 | (a+4)*(b+1) / (x+4)*(y+1),24,13 | "Austrian" "2026" "Czakler" Lean inequality | No exact |
| BMO2025Q1 | ramp,prime; divisibility,prime power,three distinct | "BMO" "2025" "ramp" Lean | No exact |
| CJMO2025J1 | arithmetic progression/sequence,cube,infinitely; contains 1 | "CJMO" "2025" "cubes" Lean | No exact |
| CJMO2026J1 | distinct,29,285; sum of squares,29,distinct | "CJMO" "2026" "285" Lean | No exact; unrelated Gaussian-integer hit |
| CJMO2026J3 | a-2*x,b-2*y,coprime; triangle,lattice,coprime,sum | "CJMO" "2026" "lattice" Lean | No exact |
| COMC2000A2 | -9,18,-27,36,180 | "COMC" "2000" "alternating" Lean | No exact; unrelated polynomial numeric hit |
| COMC2018C1 | pentagonal,triangular,pyramid; pentagonal,pyramid,prism; pentagonal,330,120 | "COMC" "2018" "pentagonal" Lean | No exact |
| CSMC2025B3 | complement,sequence,geometric; 2025,2026,2027,2028,arithmetic,6075 | "CSMC" "2025" "complement" Lean | No exact |
| Euclid2024Q5b | parabola,5t,6t; 5*t^2,6*t,4*t*x | "Euclid" "2024" "intercepts" Lean parabola 5t | No exact |
| Euclid2026Q5b | square,parabola,320; x^2-4,24,sqrt,5 | "Euclid" "2026" "square" Lean parabola 320 | No exact |
| Euclid2026Q8B | obtuse,100,perimeter,integer; obtuse,congruence,100 | "Euclid" "2026" "obtuse" Lean 100 | No exact |
| Euclid2026Q8a | triangle,cuv,diameter; tangent,diameter,bu,uc | "Euclid" "2026" "CUV" Lean tangent | No exact; Compfiles unrelated IMO construction |
| Euclid2026Q9b | isosceles,perimeter,area,at most two | "Euclid" "2026" "isosceles" Lean perimeter area | No exact |
| MR2026S728 | p^3-q^3,3*p*q*r,r^3; 3pqr | "S728" "Mathematical Reflections" Lean | No exact |
| NRICHRationalCycle | 1/(1-x),2000; TeX fraction; f(f(f(x))),period,3 | "NRICH" "2000" Lean function recurrence | No exact; mathematical order-three background in Mathlib |
| SwissMO2025N1 | gcd(a+b,ab),gcd(a,b); gcd(a+b)(a*b),gcdab; gcd,a+b,ab,quotient | "Swiss" "2025" "gcd" Lean olympiad | No exact; related coprime special case |

### Related results and explicit distinctions

- **Austrian2024JuniorRegionalP1:** Workbook `lean_workbook_55112` and `lean_workbook_plus_19082` feature similar rational expression. The latter states a different lower bound involving `1/x+1/y+2`; the former uses squared terms and differs in hypotheses/conclusion. Neither is the exact `x+y=1`, lower bound 6, equality iff both variables equal one half.
- **Austrian2025PreliminaryP1:** Workbook `lean_workbook_1136`, `lean_workbook_47805`, `lean_workbook_plus_36704`, `lean_workbook_plus_65212` contain the same cyclic denominator pattern but different asserted bounds or expressions. None is the exact product of the sum a+b+c with the cyclic expression being strictly greater than 4.
- **SwissMO2025N1:** Workbook `lean_workbook_plus_24512` and `lean_workbook_plus_52501` are coprime special cases, not the complete statement for arbitrary positive inputs and the positive-integer quotient. 
- **NRICHRationalCycle:** Mathlib contains the modular group relation `ModularGroup.T_S_rel`, related order-three behavior of the projective action generated by S, T, and Möbius transformations on the upper half-plane. See [SpecialLinearGroup.lean](https://github.com/leanprover-community/mathlib4/blob/c44e0c8ee63ca166450922a373c7409c5d26b00b/Mathlib/LinearAlgebra/Matrix/SpecialLinearGroup.lean#L482-L490) and [UpperHalfPlane/Basic.lean](https://github.com/leanprover-community/mathlib4/blob/c44e0c8ee63ca166450922a373c7409c5d26b00b/Mathlib/Analysis/Complex/UpperHalfPlane/Basic.lean#L362-L372). This is well-known underlying mathematics but does not directly state the real-valued partial-domain recurrence x↦1/(1−x), domain exclusions 0,1, or its indexed evaluation at 2000. If “already formalized” is defined to encompass mathematical generalizations and equivalents rather than exact statements, this module has elevated novelty risk; no exact public recurrence match was found.
- **Euclid2026Q8a:** Compfiles lexical hit [IMO 1962 P5](https://github.com/dwrensha/compfiles/blob/3bea83daec5469bae39cb4db5e2b2143347548c2/Compfiles/Imo1962P5.lean) asks to construct a fourth point on a circle so ABCD has an incircle, a distinct problem from the Euclid fixed-radius tangent/diameter triangle area. Not a match.

## Limitations and recommended public labeling

Public indexing is incomplete; equivalent mathematical statements can be represented with different variables, rearrangements, abstractions or encodings. This is a targeted search of pinned corpora and web results, not exhaustive discovery across all Lean repositories, private work, proofs embedded in generated outputs, or all Mathlib versions. Exact prior public statements are disqualifying for the user's strict count even when they use `sorry`; unknown proof status must not be misrepresented. Retain the excluded file as a referenced reproof rather than deleting history. For the other 19 use “no exact prior public Lean statement found in the specified bounded search as of 2026-12-26,” never “first worldwide.” The audit does not certify novelty of the original mathematics.

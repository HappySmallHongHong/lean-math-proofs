# Batch17: ten locked independently authored journal problem propositions

Primary source throughout: Andy Liu, *Heaven and Earth*, **Mathematics Competitions** 25(2) (2012), printed pp.9–33, [WFNM original journal PDF](https://www.wfnmc.org/Journal%202012%202.pdf). This is a mathematics education/competition journal article, not claims of research novelty. Exact propositions below are our own mathematical paraphrases. PDF p = printed p+4. Source answers independently checked.

| Module | Primary question; solution (printed pp.) | Main precise mathematical content |
|---|---|---|
| HeavenEarth2012Earthly4 | [WFNM PDF p14](https://www.wfnmc.org/Journal%202012%202.pdf#page=14); Earthly 4 p10; p18 | Lists of two allowed directed knight moves have total coordinate displacement 3 times length; displacement (2009,2008) uniquely requires 1339 moves. Concrete list of 670 and 669 moves. |
| HeavenEarth2012Earthly5 | [WFNM PDF p14](https://www.wfnmc.org/Journal%202012%202.pdf#page=14); Earthly 5 p10; p18 | Three 100-word lists with distinct words within each list, removing every shared word, have 61 and 80 A/B-only words. Seven Venn atom counts prove C-only minimum 41, attained by nonnegative counts (61,80,41,0,39,20,0), each atom realizable by disjoint fresh words. |
| HeavenEarth2012Earthly9 | [WFNM PDF p14](https://www.wfnmc.org/Journal%202012%202.pdf#page=14); Earthly 9 pp10–11; p20 | Seven Boolean variables on cyclic adjacency; each true (truthful Knight) iff exactly one adjacent false (Knave). Exact classification: all false; finite seven-variable case proof. |
| HeavenEarth2012Earthly10 | [WFNM PDF p15](https://www.wfnmc.org/Journal%202012%202.pdf#page=15); Earthly 10 p11; p20 | Suffix in 0–99 appended to 345 with divisibility by 36. Exact finite set of suffixes {24,60,96}; arithmetic mean 34560, verified as sum=34560×card and card=3. |
| HeavenEarth2012Earthly13 | [WFNM PDF p15](https://www.wfnmc.org/Journal%202012%202.pdf#page=15); Earthly 13 p11; pp20–21 | Centre/inner/outer scores 10/8/5, equal centre+inner counts, misses one quarter, score 99. Counts exactly 3,3,9,5, total 20; both directions checked. |
| HeavenEarth2012Earthly14 | [WFNM PDF p15](https://www.wfnmc.org/Journal%202012%202.pdf#page=15); Earthly 14 p11; p21 | Exactly 100 fishermen, catches 1–7, cumulative counts at 1–6 equal 30,65,80,87,95,98. Seven histogram counts determined exactly; weighted total 245. |
| HeavenEarth2012Earthly18 | [WFNM PDF p16](https://www.wfnmc.org/Journal%202012%202.pdf#page=16); Earthly 18 p12; p22 | Six buckets 15,16,18,19,20,31; one cottage-cheese bucket, milk aggregate twice sour-cream aggregate. Cottage volume necessarily 20 via congruence, attained by 16+19+31 and 15+18 respectively. |
| HeavenEarth2012Earthly19 | [WFNM PDF p16](https://www.wfnmc.org/Journal%202012%202.pdf#page=16); Earthly 19 p12; p22 | Least positive integer whose remainder modulo base-10 digit sum is 22: 689. General definition uses Mathlib Nat.digits, bounded three-digit identity proved before trusted-kernel finite minimality check. |
| HeavenEarth2012Earthly24 | [WFNM PDF p16](https://www.wfnmc.org/Journal%202012%202.pdf#page=16); Earthly 24 p12; p24 | 30 pikes, each sated fish has eaten three, distinct victims across fish, at least one survivor. Injection from Fin k×Fin3 into Fin30 not surjective forces k≤9; explicit 9×3 injection with survivor and strictly increasing victim index, allowing reverse chronological eating schedule. |
| HeavenEarth2012Heavenly6 | [WFNM PDF p17](https://www.wfnmc.org/Journal%202012%202.pdf#page=17); Heavenly 6 p13; p25 | Circle of 1000 positions, stride 15 starting at label1 (zero-based residue0). Marked iff zero-based residue divisible by5; exact Finset complement cardinal 800. General modular reachability plus kernel count. |

## Bounded public exact prior-art screening, 2026-12-26 Shanghai
Checked 922-main baseline catalogue and content, prior exclusions, actual pinned mathlib and miniF2F/ProofNet/CompFiles, full 140214 canonical Workbook+Plus natural-language and formal-statement corpus. Distinctive exact formula/natural words, numeric-result variants and source-title/identifier checked; public web queries paired with Lean, Lean4, GitHub, ATLAS/Trough, Pith/CSLibFrontier for relevant aliases. No precise matching prior Lean declaration (including unfinished/wanted) or direct strong coverage located. This is limited search evidence, not global first-formalization proof.

Canonical query groups (all substrings in each group; case-normalized):
- E4: 2009+2008+1339 or 2009+2008+knight: 0.
- E5: words+61+80 or 100+61+80+41: 13 broad numeric hits, inspected all; unrelated harmonic products, polynomial identities, huge numerals, sum-of-squares digit iteration.
- E9: knight+knave+neighbor+(seven or 7): 0.
- E10: 345+36+digit or 34560+36: 0.
- E13: 99+10+8+5+(target or shots): 0.
- E14: fisher+245 or fisher+30+65+80: 0.
- E18: 15+16+18+19+20+31+milk OR cottage cheese+bucket: 0.
- E19: 689+22+digit or digit+sum+remainder+22: 0.
- E24: pike+30 or fish+eaten+30: 0.
- H6: 1000+15+unmarked or 1000+800+marked or circle+1000+15: 0.

Web searches by full source title and exact distinctive phrases returned original WFNM journal and ordinary unrelated sources, not precise Lean statements. Mathlib has generic modular arithmetic and finite-cardinality principles, not these exact source-specific propositions. Existing baseline *Heaven and Earth* reprints Heavenly 13 (CruxMA156), Heavenly 14 (CruxMA232), Heavenly 21 (CruxMA229) expressly excluded; Earthly 3 prior errata also not counted. Unrelated alternate source hit excluded from novelty claim; no known precise same reprint in baseline. 

Each adjacent .log is actual Lean4.19.0 strict compile, all EXIT=0 under `lake env lean -DwarningAsError=true ABS_FILE` in lean-math-proofs-batch17, pinned Mathlib c44e0c8ee63ca166450922a373c7409c5d26b00b. No sorry/admit/native_decide/custom global axiom. Standard axioms only, or none. Bounded finite checks use kernel `decide`, not native execution. Research copies of primary article are not deliverables; do not publish them.

Alternate provenance for E24 independently found: University of Toronto Math Club, January 21, 2001, Quiz 3.1 Problem 3, [archived primary problem sheet p1](https://www.math.utoronto.ca/oz/turgor/Howtosolve3.pdf#page=1). Targeted Lean pikes/sated/30 Toronto Math Club 2001 and Howtosolve3 alias searches returned ordinary source sheet only, not Lean.

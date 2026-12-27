# Batch 20: journal-sourced discrete and algebraic results (10 modules)

Audit date: 2026-12-27. Lean 4.19.0 and pinned Mathlib. All entries below are
independent, original Lean proofs of source-specific mathematical propositions.
The scope is research-journal algebra/combinatorics, not competition problems,
and no paper-wide formalization or world-first priority is claimed.

| Module | Publication and primary location | Verified mathematical target / declarations |
|---|---|---|
| AbuKhuzamRegularDRing | H. Abu-Khuzam, H. E. Bell, A. Yaqub, *Structure of rings with a condition on zero divisors*, Scientiae Mathematicae Japonicae Online 4 (2001), 805–810, Lemma 2 and Theorem 5(iv), [pp.805,807](https://www.jams.jp/scm/contents/Vol-4-9/4-86.pdf#page=3). | A ring whose left/right zero divisors are nilpotent has only trivial idempotents; with von Neumann regularity all nonzero elements possess a two-sided inverse. Unital version (as in modern Lean algebra); conclusion directly witnesses both products. `idempotent_trivial`, `regular_D_ring_inverses`. |
| HarmanciStarBooleanLike | A. Harmancı, H. Chen, A. Ç. Özcan, *Strongly nil *-clean rings*, J. Algebra Comb. Discrete Appl. 4(2) (2017), 155–164, Def.3.1 and Cor.3.4 [pp.159–160](https://dergipark.org.tr/en/download/article-file/267247#page=6). | Every star-Boolean-like ring is commutative: star fixes each idempotent and all products (a−a²)(b−b²) vanish. Direct noncommutative polynomial/decomposition proof of Cor.3.4; does not claim the full characterization Thm3.3. `central_idempotents`, `commutative`. |
| JurasCircularCommutator | M. Juráš, M. Ursul, *On commuting probabilities in finite groups and rings*, J. Algebra Comb. Discrete Appl. 9(1) (2022), 9–15, [Lemma 3.1, p.12](https://dergipark.org.tr/tr/download/article-file/2186910#page=4), DOI [10.13069/jacodesmath.1056492](https://doi.org/10.13069/jacodesmath.1056492). | Under the associative nilpotent-ring class ≤3 condition, circle multiplication a+b+ab has the explicit inverse −a+a², commutators coincide with ring differences ab−ba, their circle product equals the sum, and they commute with every element (class ≤2). No finiteness restriction needed for these assertions; does not claim the probability theorem. `circ_assoc`, `circ_inverse`, `circle_commutator`, `commutators_add`, `commutators_central`. |
| KhashanWeakNPotentProduct | H. A. Khashan, A. H. Handam, *(Weakly) n-nil cleanness of the ring Z_m*, Communications Faculty of Sciences University of Ankara Series A1 Mathematics and Statistics (2018 publication; online 2017), pp.29–37, [Proposition 2, p.31](https://dergipark.org.tr/en/download/article-file/594409#page=3). | Nonempty finite ring product is weakly n-nil-clean iff there is one weakly n-nil-clean factor and every other factor is n-nil-clean. Source assumes at least two factors, n≥2; proved for all nonempty finite products and n. Arbitrary noncommutative product, uniform nilpotence exponent explicitly constructed, negation changes plus to minus. `minus_neg_iff`, `nilpotent_pi_iff`, `plus_pi_iff`, `minus_pi_iff`, `weak_product_iff`. |
| KurlbergSumFreeOverlap | P. Kurlberg, J. C. Lagarias, C. Pomerance, *On sets of integers which are both sum-free and product-free*, Integers 12B (2012/13), A4, [Lemma 4, p.4](https://math.colgate.edu/~integers/a4intproc11/a4intproc11.pdf#page=4), arXiv [1201.1317](https://arxiv.org/abs/1201.1317). | For a,b∈positive sum-free S, number of elements common to a+S(x−a), b+S(x−b) is ≥3|S(x)|−x−a−b. Finite truncation uses natural cutoffs; the source real-cutoff statement follows at floor(x), which leaves both finite translated sets unchanged and makes its RHS only larger. All bounds are in integers, avoiding natural truncated subtraction. `cut_card_lower`, `overlap_bound`. |
| PBWCompatibleIdempotents | M. Hamidizadeh, E. Hashemi, A. Reyes, *A classification of ring elements in skew PBW extensions over compatible rings*, Int. Electron. J. Algebra 28 (2020), 75–97, [Proposition 3.10 p.85](https://ieja.net/files/papers/volume-28/5-V28-2020.pdf#page=11), DOI [10.24330/ieja.768178](https://doi.org/10.24330/ieja.768178). | If each σ_i is a zero-product-compatible ring endomorphism and δ_i a zero-product-compatible σ_i-derivation, then any idempotent e obeys σ_i(e)=e, δ_i(e)=0. This uses just the single-operator consequences of the source multi-index compatibility conditions; no reversibility or extension hypothesis is actually required in the proved implication. `idempotent_fixed`. |
| TinWeakNilCleanQN | P. H. Tin, *Rings in Which Every Quasi-nilpotent Element is Nilpotent*, Turk. J. Math. Comput. Sci. 17(1) (2025), 75–81, [Proposition 2.24, p.79](https://dergipark.org.tr/en/download/article-file/4772190#page=5). | Strongly weakly nil-clean implies QN, i.e. equality of algebraic quasi-nilpotents and nilpotents. Exact source definitions, signed decomposition, no commutative-ring restriction. `nilpotent_qn`, `qn_neg`, `positive_decomp`, `strongly_weakly_nil_clean_is_QN`. |
| TrevinoBalancedCongruence | E. Treviño, *On sets whose subsets have integer mean*, Integers 21 (2021), A79, [Lemma 1 first conclusion, p.3](https://math.colgate.edu/~integers/v79/v79.pdf#page=3) (also [author archive](https://campus.lakeforest.edu/trevino/OnSetsWithIntegerMean.pdf#page=3)). | Every two elements of a finite integer set whose nonempty subsets have integral arithmetic means are congruent modulo lcm(1,…,|A|−1). Explicit shared (k−1)-subset, divisibility, and finite LCM conclusion; zero-cardinality subset condition is vacuous. Does not claim the separate maximal-sum conclusion of the Lemma. `pairwise_dvd`, `pairwise_modeq`, `pairwise_lcm`. |
| WeakNilCleanIndexTwo | A. Cîmpean, P. Danchev, *Weakly nil-clean index and uniquely weakly nil-clean rings*, Int. Electron. J. Algebra 21 (2017), 180–197, Definitions 2.1–2.3, [Proposition 2.18 p.185](https://ieja.net/files/papers/volume-21/12-V21-2017.pdf#page=6). | If each element has at most two possible idempotent witnesses in a weak nil-clean representation (the source supremum bound wnc(R)≤2), then 2es(1−e)=0 for every idempotent e and s. Exact index bound represented by the equivalent three-witness pigeonhole property; explicit Peirce square-zero witnesses. `peirce_witness`, `peirce_double_zero`. |
| ZabavskyClearScaling | B. V. Zabavsky, O. V. Domsha, O. M. Romaniv, *Clear rings and clear elements*, Matematychni Studii 55 (2021), 3–9, [Proposition 3 p.5 and Lemma 1 p.6](https://matstud.org.ua/ojs/index.php/matstud/article/download/126/59#page=4), DOI [10.30970/ms.55.1.3-9](https://doi.org/10.30970/ms.55.1.3-9), preprint [arXiv:2005.03387](https://arxiv.org/abs/2005.03387). | Clear element iff both left and right multiplication by a common unit give clean elements, and every unit-regular element is clear. Genuine units and explicit witnesses. Paper cites earlier work for Lemma 1; no claim of new mathematical result. `clear_iff_unit_scaled_clean`, `unit_regular_is_clear`. |

## Bounded prior-art screen

- Complete canonical local Lean Workbook + Plus corpus (140214 entries), pinned
  Mathlib 6305 source modules, current project baseline 1102, Compfiles 683,
  ProofNet 131, miniF2F 492 (actual counts in `research/screen.log`). Search
  patterns cover the exact source-specific names, formulas and natural synonyms
  in both natural and formal statements; see `research/screen.py` and its
  complete captured output. No exact matches in Workbook or project, and no
  pertinent public benchmark matches. Mathlib's primary-ideal quotient zero
  divisor/nilpotent lemma is related to D-rings in the commutative setting but
  neither states nor directly proves the noncommutative regular D-ring result.
- Targeted public web searches combining source names/authors/identifiers or
  formula keywords with Lean, GitHub, Pith, ATLAS, theorem_wanted and Trough
  yielded sources and ordinary expository matches, not exact Lean proofs or
  unfinished exact declarations. For Treviño, also searched the motivating 31st
  Mexican Mathematical Olympiad 2017 problem 2 ("balanced", 12859, 2017).
  The present target is the general LCM lemma, not that numerical problem.
  For Kurlberg, searched the title and author plus translated-sumset intersection
  and ATLAS/Trough. For specialized algebra names used D-ring zero divisor
  nilpotence + regular division; star-Boolean-like; strongly weakly nil-clean
  + quasi-nilpotent; clear + unit-regular; weakly nil-clean index; compatible
  skew PBW + idempotent; circle commutator of nilpotent ring; weakly n-nil-clean
  products. Public search is bounded, not a guarantee of global first.
- Inspected relevant prior project modules Batch12 WeaklyNilCleanRing (commutative
  weak nil-clean implies cubic nilpotence/reduced cases), Batch13 ZhouNilCleanRing
  (two tripotents + nilpotent), Batch14 WeaklyPreciousRing (idempotent + unit +
  nilpotent), Batch15 UURing (units 1+nilpotent and clean iff nil-clean), Batch09
  BooleanLikeAlgebra (multi-ary pure algebra, not star Boolean-like rings),
  Batch19 WeiLiWeaklyNormalRing (corner identity equivalence). They do not state
  or directly subsume these ten targets. Related mathlib lemmas (unit cancellation,
  commuting nilpotent products, cardinalities, finite LCMs) are general tools,
  not the source-specific propositions.
- Every source target is from primary journal PDF; no third-party Lean code or
  source prose is copied. Local source scans are research-only and not included in
  publication. No exact public Lean declaration accepted.

## Verification

Each top-level file was independently invoked through
`lake env lean -DwarningAsError=true` with Lean4.19.0. Each corresponding log is
the actual final output. All substantive declarations explicitly audited with
`#print axioms`; no sorry/admit/native_decide/global user axioms. Only propext,
Classical.choice, Quot.sound or fewer are reported. `SHA256SUMS` covers the
10 Lean files, 10 final logs and this manifest.

Excluded: Khashan–Handam Proposition 3 converse is false as stated (not
used among the ten). See separately verified erratum; no count increment.
Weakly UU lemma investigated but not selected. 


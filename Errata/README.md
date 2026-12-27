# Independently checked mathematical corrections / 独立数学勘误

During formalization we sometimes encounter a precisely stated mathematical error in a publication. This directory records only corrections supported by a verified counterexample (or direct contradiction) and a rigorous proof of the stated corrected result. It is an educational, AI-assisted project, not a peer-reviewed errata service. Neither the original authors nor the publishers are implied to have endorsed our notes. We do not infer a whole paper is invalid from a local error, and we welcome corrections to our own findings.

本目录只收录已核实的局部错误，每条列出文献、原命题的准确问题、反例、修正命题与经过 Lean 检查的证明，并明确修正适用范围。区分数学实质问题与轻微笔误；不代表原作者或期刊已经确认，也不由局部错误推断整篇论文无效。

| Paper / 文献 | Precise issue / 具体问题 | Verified correction / 修正 |
|---|---|---|
| [Zhang–Xi (2026), Theorem 3.8](ZhangXi-2026-Theorem3.8.md) | Unnecessary and false extra necessary condition in reverse inequality / 反向不等式额外必要条件错误 | Two exact universal equivalences and universal counterexample |
| [Xu–Sun–Chen (2026), Lemma 4](XuSunChen-2026-Lemma4.md) | Strict negative on a closed interval contradicts zero endpoint; minor endpoint typo / 区间端点笔误 | Strict negativity on [0,1), endpoint zero |
| [Meštrović (2024), eight-means chain](Mestrovic-2024-EightMeans.md) | Seventh link has a concrete strict reversal / 第七项严格反例 | Corrected upper bound by arithmetic mean, precise equality |
| [Crux MA263 (2024)](Crux-2024-MA263-MA288.md) | Intermediate length expression typo / 中间长度公式笔误 | Correct expression; final identity unchanged |
| [Crux MA288 (2024)](Crux-2024-MA263-MA288.md) | French boundary translation contradicts itself / 法语边界条件矛盾 | English condition and corrected count 99 |
| [Chesneau (2026), Theorem 4.1 and Cor. 4.2](Chesneau-2026-UniformWeights.md) | Equal-weight equality clause false / 等权并非等号充分条件 | Counterexample and exact corrected equality iff for the three-variable quadratic case |
| [Rădulescu et al. (2012), Theorem 3.5](Radulescu-2012-PsiCodomain.md) | Natural-number codomain contradicts the logarithmic formula / 陪域笔误 | Exact bracket 5 < ψ(1) < 6; positive real codomain |
| [Chesneau (2025), Theorem 3.1](Chesneau-2025-SigmoidSubadditivity.md) | Global subadditivity fails for opposite signs / 全实域次可加性错误 | Smooth counterexample; corrected non-strict same-sign statements |
| [Crux MA294 (2025)](Crux-2025-MA294.md) | Rejected solution branch arithmetic typo / 中间算术笔误 | x=14, x+3=17; final answer unchanged |
| [Ren–Ighachane–Sababheh (2025), Theorem 5 Eq. (13)](Ren-2025-JensenMercer.md) | Plus sign in reverse bound gives false claim / 反向估计符号错误 | Exact quadratic counterexample; corrected finite weighted bound and concave reversal |
| [Ren–Ighachane–Sababheh (2025), Theorem 8 Eq. (20)](Ren-2025-JensenMercer.md) | Extra midpoint coefficient makes false claim / 多余系数 | Exact constant-function counterexample; corrected finite weighted reflected bound |
| [Crux MA239 (2024), Case 4](Crux-2024-MA239.md) | A quadratic root is misprinted / 方程整数根笔误 | Correct roots −1 and 2; subsequent case rejection unchanged |
| [Zuo–Ren (2026), Theorems 2.1–2.3](ZuoRen-2026-SignedPowerGap.md) | Signed-value ratio fails, and zero denominator needs a domain condition / 有符号取值与分母范围 | Two exact counterexamples; nonnegative transformed function and positive gap for ratio, universal cross-multiplied correction |
| [Zuo–Ren (2026), Theorem 2.5(i)](ZuoRen-2026-DecreasingPowerRatio.md) | Incorrect stronger coefficient for decreasing case / 递减情形下界系数错误 | Exact affine counterexample; corrected sharp α/β lower bound |
| [Stević (2026), Lemma 3 Eq. (18), positivity clause](Stevic-2026-LogRatioPositivity.md) | Negative allowed β gives negative ratio / 负β反例 | Exact counterexample; β≥0 iff uniform positivity for fixed k≥2 |
| [Christensen–Crane (2005), arXiv v2 Axiom 9](ChristensenCrane-2005-CausalSiteAxiom9.md) | Intermediate region need not be nonempty as printed / 中间区域缺失非空条件 | Two-point counterexample; corrected powerset model for any poset |
| [Marín et al. (2018), accepted manuscript Proposition 3.1](MarinEtAl-2018-ReferentialSuccess.md) | Three stated properties do not imply cross-target rank comparison / 缺失目标交换对称性 | Exact two-target counterexample and corrected rank order under swap equivariance |
| [Suppes (1972), proof of Theorem 3](Suppes-1972-MidpointSign.md) | Intermediate midpoint subtraction sign / 中间等式符号笔误 | Corrected midpoint sum recurrence; theorem not refuted |
| [Bošnjak et al. (2024), Cor. 1 Eqs. (11)–(12)](Bosnjak-2024-Corollary1.md) | Derivative supremum on an insufficient interval / 导数界区间不足 | Exact sixth-power counterexample; both bounds repaired by controlling derivative on [0,a+b] |
| [Sayyari–Furuichi–Barsam (2025), proof of Theorem 2.5(1)](Sayyari-2025-MidpointDirection.md) | Reversed direction in summed proof line / 汇总不等式方向笔误 | Exact reciprocal-square counterexample; correct paired midpoint inequality, theorem unchanged |
| [Jekl–Rebenda (2026), Theorems 6–7](JeklRebenda-2026-InverseDomain.md) | Inverse tangent used outside stated range; proof lower-bound inference reversed / 反函数范围与证明推理错误 | Exact range, undefined input 3/5, corrected inverse comparison on (0,1/2] and original forward bounds |
| [Harding–Wilce, author-hosted draft Definition 4](HardingWilce-TestSpaceDefinition4.md) | Complementary union is incorrectly stated as an event / 互补事件并集应为完整测试 | Literal all-perspective consequence, two-outcome counterexample and corrected finite test-space laws |
| [Jekl–Rebenda (2026), Corollary 3](JeklRebenda-2026-Corollary3.md) | Claimed lower bound on exponent permits false inequality / 指数约束方向不足 | Exact rational counterexample; sufficient corrected exponent range 0<s≤min(α/β,1) |
| [Lahwate et al. (2026), Theorem 2.8](Lahwate-2026-Theorem2.8.md) | Geometric h-convex upper ratio fails under printed hypotheses / 几何 h 凸上界反例 | Exact constant-function counterexample; corrected arithmetic-coordinate pair, stronger reciprocal axiom recovers upper bound |
| [Jekl–Rebenda (2026), Corollary 4](JeklRebenda-2026-Corollary4.md) | Radical bound fails for printed exponent domain s≥1 / 根式界的指数范围错误 | Exact rational counterexample via quadratic equivalence; corrected sufficient 0<s≤1 |
| [Abi-Khuzam (2000), Proposition 2](AbiKhuzam-2000-Equality.md) | Nonnegative equality clause omits zero cases / 非负情形遗漏零边界等号 | Exact counterexample and corrected iff all strictly positive entries are equal |
| [Symmetry (2021), affine singquandle Example 1](AffineBondle-2021-Examples1-2.md) | Missing coefficient condition / 缺失参数条件 | Mod5 counterexample and exact field product condition; prior mathematical correction credited |
| [Symmetry (2021), affine bondle Example 2](AffineBondle-2021-Examples1-2.md) | Restriction fails for permitted trivial quandle / 平凡拟群反例 | Mod5 counterexample and exact field condition including α=1 |
| [Witkowski (2015), Theorem 10.2 Eq. (23)](Witkowski-2015-SineMeanSign.md) | Inconsistent sign in sine mean / 分子绝对值与正弦参数符号不一致 | Exact sign counterexample and repaired symmetric two-sided bound |
| [Crux MA96(b) (2020 problem, 2021 solution)](Crux-2020-MA96-Radius.md) | Radius missing absolute value for negative ordinates / 负纵坐标时半径缺绝对值 | Correct radius, exact characterization and existence; coincident points clarified |
| [Jakšetić–Pečarić (2015), Theorem 5 Eq. (9)](JakseticPecaric-2015-Theorem5.md) | Reversed endpoints make mass interval empty / 测度区间端点反写 | Exact Dirac counterexample and corrected finite-measure inequality |
| [Abdellaoui et al. (2024), Theorem 7 Eq. (7)–(8)](Abdellaoui-2024-Thms7-8.md) | Concave-case premise also needs reversal / 凹情形比较前提亦须反向 | Two-term counterexample and general finite-sum repair |
| [Abdellaoui et al. (2024), Theorem 8 Eq. (9)–(10)](Abdellaoui-2024-Thms7-8.md) | Concave-case premise also needs reversal / 凹情形比较前提亦须反向 | Separate two-term counterexample and general finite-sum repair |
| [Mahajne–Volij (2020) working paper, Example 1](MahajneVolij-2020-Example1-Claim1.md) | Displayed menus do not witness WARP failure / 原菜单组合未构成WARP违规 | Exact original check and corrected three-alternative example |
| [Mahajne–Volij (2020) working paper, Claim 1 Eq. (1)](MahajneVolij-2020-Example1-Claim1.md) | Even-cardinality tail index off by one / 偶数规模尾部索引差一 | Exact corrected median cardinality and proper induction subset |
| [Yiarayong–Wachirawongsakorn (2018), Example 2](Yiarayong-2018-PSRU-Example2.md) | Wrong distinguished constant in division model / 除法模型指定常元应为零 | Exact counterexample, unique valid constant, and non-BE model |
| [Yiarayong–Wachirawongsakorn (2018), Theorem 12 Eq. (29)](Yiarayong-2018-PSRU-Theorem12.md) | Membership variable is wrong / 隶属度变量错误 | Boolean counterexample and exact corrected equivalence for fuzzy filters |
| [Goswami–Páles (2023), Proposition 3.4](GoswamiPales-2023-AbsoluteSlope.md) | One-sided slope insufficient / 单侧斜率条件不足 | Exact open-interval counterexample and general corrected absolute-slope theorem |
| [Montalvo–Reynal-Querol (2008), Property 1b & Theorem 2](MontalvoReynalQuerol-2008-SplitBoundary.md) | Strict split fails at allowed boundary / 分割边界严格不等式错误 | Exact equality counterexample and corrected weak iff α≥1 for arbitrary finite splits |
| [Pasupuleti (2026), Theorem 2.3 & Remark 2.4, inspected publisher HTML](Pasupuleti-2026-HarmonicBalance.md) | Harmonic mean incorrectly below minimum / 调和平均数界方向错误 | Exact counterexample, corrected strict interval and exact weight comparison |
| [Marcus (1969), Proposition 3 proof](Marcus-1969-CurrySeed.md) | Seed word yields extra word a / 种子串笔误 | Exact generated-language equivalences and corrected seed in standalone companion |
| [Ren (2026), Corollary 2.4](Ren-2026-LogConvexRange.md) | Missing nonnegative-log hypothesis / 缺失对数非负条件 | Exact positive log-convex counterexample and full corrected chain for f≥1 |
| [Ren (2026), Theorem 2.6](Ren-2026-RatioDomain.md) | Undefined zero gap ratios / 零分母 | Two affine examples, corrected denominator-free inequalities and positive-denominator equivalences |
| [Echenique–Fryer (June 2006 author manuscript), Lemma 6(2)](EcheniqueFryer-2006-SpectralBound.md) | Irreducibility does not ensure strict modulus dominance / 不可约不保证模严格支配 | Irreducible ±1 eigenvalue counterexample, arbitrary finite weak modulus bound given positive eigenvector |
| [Zhang–Xing–Wu (2012), Theorem 4.12](ZhangXingWu-2012-IFSSimilarity.md) | Complement-zero not implied by inclusion axioms / 包含度不足以推出补集相似度零 | Paper’s own two-object formula gives 1/2; corrected S2–S4 and exact extra condition, linked main proof |
| [COMC2018 B3 official solution](COMC-2018-B3-Typo.md) | Local wrong starting value / 起始值笔误 | Exact doubling-sum calculations, correct final answer unchanged, linked main proof |
| [Sababheh–Furuichi–Moradi (2023), Remark 2.1 p.353](Sababheh-2023-RadicalDerivative.md) | Wrong derivative denominator / 导数分母笔误 | Exact derivative and counterexample −1/4 vs −1; derivative sign unchanged |
| [Marinescu et al. (2013), unnumbered lemma p.157](Marinescu-2013-MatrixDefiniteness.md) | Unqualified positive definiteness / 缺失非零条件 | Positive semidefinite always; positive definite iff all a_i≠0; matrix counterexample |
| [Andy Liu (2012), Earthly 3 solution p.18](WFNM-2012-Earthly3-Faces.md) | Face label and arithmetic typo / 面数标签及算术笔误 | 108 uncoloured faces, not 158; correct final 12g unchanged |
| [Crux MA86 (2021) solution p.124](Crux-2021-MA86-Difference.md) | Sum printed instead of difference / 和差符号笔误 | Initial-value contradiction, six-periodic difference and final equality under recurrences |
| [COMC2016 C1(b)–(c)](COMC-2016-C1-RepairMagnitude.md) | Positive repair magnitude wording excludes already-AP case / 修正量可为零 | Exact zero witness in main checked module; nonnegative magnitude and same relation |

| [Andy Liu (2012), Earthly 9 p.20](WFNM-2012-Earthly9-KnightPeriod.md) | Alternation inference invalid / 交替推论错误 | Period 3; exact six-seat counterexample, seven-seat answer unchanged |
| [Andy Liu (2012), Earthly 25 p.24](WFNM-2012-Earthly25-Maxima.md) | Minimum/maximum word swap / 最大最小笔误 | Sharp 23/12 maximum; strictly smaller example |
| [Andy Liu (2012), Heavenly 6 p.25](WFNM-2012-Heavenly6-Wrap.md) | Repeated wrap label and insufficient period argument / 环形编号及周期 | Correct 1002→2, exact period 200; final 800 unchanged |
| [Quesada (2011), author manuscript Props.3.7–3.8](Quesada-2011-Egghe-AxiomConflict.md) | Four printed laws inconsistent; previous criticism credited / 公理不相容 | Exact finite contradiction and two smaller concrete counterexamples |

| [AlAhmadi (2026), Prop.2.7(2)](AlAhmadi-2026-Prop2.7-Commutation.md) | Commutation with conjugation insufficient / 与共轭可交换并不足 | Exact complex 2×2 counterexample; sufficient corrected single-operator condition, all m |
| [Andy Liu (2012), Heavenly17, solution p.30](WFNM-2012-Heavenly17-Ranks.md) | Wrong existence witness and extrema / 构造与极值选择错误 | Exact rank reversal, proof correction; final 110 unchanged |
| [WFNM Tournament of the Towns Spring 2017 P3](WFNM-2017-Town-PowerSums-Sign.md) | Difference labels and rational witness / 差分符号与例子类型 | Sign label reversed, corrected arithmetic, answer unchanged |
| [Badawi (2016), Section 2 opening sentence](Badawi-2016-WeakPrime-Section2.md) | Missing weakly qualifier / 缺少弱限定 | Z/4Z counterexample, general weakly prime implies weakly semiprime |
| [Scientific Reports (2022), Table 3 FGM row](ScientificReports-2022-FGM-Table3.md) | Missing product factor / 缺少乘积因子 | Grounding counterexample and corrected standard copula conditions; public prior credited |
| [Tang–Ji–Wang (2024), Theorem 1 proof p.351](Tang-2024-Theorem1-Endpoint.md) | Strict monotonicity false at endpoint / 端点单调性 | At p=1 the function is constant; theorem conclusion unchanged |
| [Furuichi–Minculete–Moradi (2023), Corollary 2.18](Furuichi-2023-Corollary218.md) | Uniform midpoint-gap constants / 中点差常数 | Explicit counterexample(s) and corrected bounded inequality, exact ideal assumptions |
| [Bin-Saad–Aown, Eq.10 and Theorem3 Eq.26](BinSaad-Aown-Hypergeometric-Truncation.md) | Truncation mismatch / 截断误差 | Finite sum correction and concrete ordinary hypergeometric counterexample |
| [Badawi (2016), Theorem 2.6](Badawi-2016-Theorem26.md) | Reverse direction lacks non-semiprime witness / 反向条件缺失 | Proper zero ideal of ℚ counterexample, corrected equivalence; linked to existing main proof |

| [Khashan–Handam (2018), Proposition 3](KhashanHandam-2018-Proposition3.md) | Converse wrongly extends from nonunits to all elements / 反向条件范围错误 | Concrete Z/3 model, corrected right-ideal nonunit statement and valid forward direction |
| [Guerrini–Madhusudanan–Kumar (2026), Theorem 5.3](Guerrini-2026-Theorem53.md) | Affine objective incorrectly assigned an interior minimizer / 仿射目标错误取内点 | Scalar counterexample and exact endpoint minimizer classification |
| [Shevlyakov et al. (2008), p.2908](Shevlyakov-2008-Hampel-interval.md) | Repeated third branch interval / 第三段区间印刷错误 | Overlap and uncovered interval counterexamples; corrected unique graph, nonnegative residual, odd reflection |
| [COMC 2004 B2(c), p13](COMC2004B2cCoefficient.md) | Intermediate coefficient typographical error | Correct quadratic identity and exact counterexample; source final answer unchanged |
| [Călugăreanu (2018), p147](Calugareanu-2018-NilpotentCount.md) | Trivial extension nilpotent count p vs p² | Exact bijection, count and corrected k=1 examples; no wider classification claim |
| [Gao–Hou (2025), Cor.2.16](GaoHou-Corollary216.md) | Non-strict radial monotonicity does not imply the pointwise converse | Exact zero-element counterexample and valid forward implication under convexity and symmetry |

| [Raţiu–Minculete (2020), Theorem 7 Eq.27](Aczel2020VarianceEndpointCorrection.md) | Endpoint observations wrongly included in nonzero gap factors / 极端点不当代入 | Counterexample (1,2), corrected weighted endpoint-excluded bound and gap identity |
| [UKMT Hamilton 2024 Q3](UKMT-Hamilton-2024-Q3-Respondent-Count.md) | Local printed respondent count 2x+6y+10z / 解析文字笔误 | Correct count 2x+5y+11z; nonempty solution witnesses mismatch; final result unchanged |
| [UKMT Maclaurin 2023 Q4](UKMT-Maclaurin-2023-Q4-Bead-Table.md) | Excluded table row printed (0,0,0) / 表格笔误 | Correct (0,0,30), still inadmissible; final solutions unchanged |
| [UKMT Hamilton 2025 Q4](UKMT-Hamilton-2025-Q4-Prime-Factorization.md) | Incorrect optional prime factorization (1817 composite) / 官方解析局部错误 | 1817=23×79; actual factorization 9085=5×23×79; PIN answer unchanged |

| [Coons, Ramsey & Strungaru (2025), Lemma 25](Coons-2025-Lemma25.md) | Display typo previously noticed by ATLAS; the source proof itself uses the corrected lower bound | Independently Lean-checked known counterexample and corrected bound; no discovery claim, uncounted |

[Verification logs and SHA-256](VERIFICATION.txt). Several notes link already-counted modules (including Batch09 CausalSite and ReferentialSuccess). The standalone companions under this directory are verified separately and not added to the repository's batch-module totals. The MA288 correction is already part of the corresponding Batch06 main module and is not counted twice. Reproduce standalone companions from the root with:

```sh
for f in Errata/*.lean; do
  lake env lean -DwarningAsError=true "$f"
done
```

No authors or publishers were contacted; these are independent mathematical observations. Where a publisher later corrects the source, we will link and distinguish that version.

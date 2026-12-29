# Lean Math Proofs

[**数学编号目录 / Numbered index**](编号目录.md) · [下载编号文件夹](编号文件夹.zip) · 1-50 · 51-100 · …

**A student-led learning experiment in formal mathematics ｜ 一个学生的数学形式化学习尝试**

This is a personal learning project initiated by an undergraduate student. The project explores independently encoded, publicly sourced mathematics problems, journal propositions and specialized axiomatic systems using Lean 4 with Mathlib. The formalization and debugging are AI-assisted; the repository documents the actual machine checks and the sources of the mathematical problems.

> **Disclaimer:** This is an exploratory learning project, not a peer-reviewed mathematical publication. We do not claim to have discovered new mathematics or to have produced the world's first formalizations. Bounded public searches did not locate directly equivalent completed Lean proofs for the qualifying candidates. Previously public but unproved matching statements and catalogue-only uncertain entries are explicitly credited where encountered. These searches are not exhaustive and do not establish priority or first formal statements. Mechanical proof checking verifies the precise formal statements in the files, not automatically that every informal source was encoded without error. Please independently review the statement-to-source correspondence and report issues. The original problems and mathematical ideas remain credited to their respective sources; the formalizations are AI-assisted.

## 浏览导航 / Browse

**推荐从主题而非批次进入。** Start with the topic index instead of historical release folders.

| 数学领域 / Fields | 数学领域 / Fields |
|---|---|
| [数论与初等代数 / Number theory & algebra](Topics/number-algebra.md) | [数学分析与不等式 / Analysis & inequalities](Topics/analysis-inequalities.md) |
| [几何、度量与拓扑 / Geometry & topology](Topics/geometry-topology.md) | [离散数学、组合与图论 / Discrete & combinatorics](Topics/discrete-combinatorics.md) |
| [抽象代数、序与格 / Algebraic structures](Topics/algebra-structures.md) | [概率、统计与不确定性 / Probability & statistics](Topics/probability-statistics.md) |
| [决策、经济与社会数学 / Decision & economics](Topics/decision-economics.md) | [逻辑、信息与计算 / Logic & computation](Topics/logic-information.md) |

- [完整主题索引 / All topics](Topics/README.md)
- [竞赛题、论文命题、公理体系 / Browse by source type](Topics/by-source.md)
- [按历次批次浏览 / Batch archive](Topics/by-batch.md)
- [机器可读主题总清单 / Topic CSV](Topics/TOPICS.csv) · [跨批次主清单 / Master CSV](CATALOG.csv)
- [独立勘误 / Source-local corrections](Errata/README.md)
- [回顾性语义质量审核 / Retrospective semantic quality audit](QualityAudit/README.md): bounded audit of 30 sampled modules, reproducible inventory and independent checks; the separate strict-checked COMC 2009 B3(c) no-model observation is counted neither as a main module nor as a correction.

The original Lean paths remain stable so links, imports and source hashes are preserved. One editorial primary field per module; interdisciplinary items can be found in source/batch indexes and via catalogue search. Topic assignments do not change proof or screening status.

## What is included

- **1462 individually checked modules (1460 qualifying candidates after the documented public screening):** first batch 20 problems; [second batch 60 modules](Batch02/README.md) (20 competition/published-sheet problems, 20 journal mathematical propositions, and 20 specialized axiomatic-system studies), plus one replacement contest problem after the stricter Batch 01 recheck; [third batch 60 modules](Batch03/README.md) (20 publicly sourced problems, 20 journal propositions, and 20 specialized axiomatic-system studies); [fourth batch 60 modules](Batch04/README.md) (20 publicly sourced problems, 20 journal propositions and 20 specialized axiomatic-system studies), plus one replacement journal proposition after the Batch 03 rescreen; [fifth batch 60 modules](Batch05/README.md) (20 publicly sourced problems, 20 journal propositions and 20 specialized axiomatic-system studies); [sixth batch 60 modules](Batch06/README.md), [seventh batch 60 modules](Batch07/README.md), [eighth batch 60 modules](Batch08/README.md), [ninth batch 60 modules](Batch09/README.md), [tenth batch 60 modules](Batch10/README.md), [eleventh batch 60 modules](Batch11/README.md), [twelfth batch 60 modules](Batch12/README.md), [thirteenth batch 60 modules](Batch13/README.md), [fourteenth batch 60 modules](Batch14/README.md), [fifteenth batch 60 modules](Batch15/README.md), [sixteenth batch 60 modules](Batch16/README.md), [seventeenth batch 60 modules](Batch17/README.md), [eighteenth batch 60 modules](Batch18/README.md), [nineteenth batch 60 modules](Batch19/README.md), [twentieth batch 60 modules](Batch20/README.md), [twenty-first batch 60 modules](Batch21/README.md), [twenty-second batch 60 modules](Batch22/README.md), [twenty-third batch 60 modules](Batch23/README.md), [twenty-fourth batch 60 modules](Batch24/README.md), and [twenty-fifth batch 60 modules](Batch25/README.md) (same categories; B25 exact-source whole verification passed). Axioms are explicit assumptions, not newly asserted global axioms; the studies verify derived consequences and concrete models.
- **Retrospective source metadata repair:** [historical audit](HistoricalAudit/AUDIT_SUMMARY.md) recovers 43 specific source links/labels and 106 missing formal-target fields from actual prior source records and Lean declarations. Proof sources remain unchanged.
- **Cumulative master register:** [CATALOG.csv](CATALOG.csv) and [catalogue guide / reproducible consistency checks](CATALOG.md) cover all 1462 individually checked modules (B25 exact-source whole integration passed).
- Source links, mathematical restatements, proof outlines, and the scope/limitations of prior-formalization searches in [SOURCES.md](SOURCES.md).
- Verification records, theorem axiom reports and SHA-256 hashes: [Batch 01](VERIFICATION.txt), [Batch 02](Batch02/VERIFICATION.txt), [Batch 03](Batch03/VERIFICATION.txt), [Batch 04](Batch04/VERIFICATION.txt), [Batch 05](Batch05/VERIFICATION.txt), [Batch 06](Batch06/VERIFICATION.txt), [Batch 07](Batch07/VERIFICATION.txt), [Batch 08](Batch08/VERIFICATION.txt), [Batch 09](Batch09/VERIFICATION.txt), [Batch 10](Batch10/VERIFICATION.txt), [Batch 11](Batch11/VERIFICATION.txt), [Batch 12](Batch12/VERIFICATION.txt), [Batch 13](Batch13/VERIFICATION.txt), [Batch 14](Batch14/VERIFICATION.txt), [Batch 15](Batch15/VERIFICATION.txt), [Batch 16](Batch16/VERIFICATION.txt), [Batch 17](Batch17/VERIFICATION.txt), [Batch 18](Batch18/VERIFICATION.txt), [Batch 19](Batch19/VERIFICATION.txt), [Batch 20](Batch20/VERIFICATION.txt), [Batch 21](Batch21/VERIFICATION.txt), [Batch 22](Batch22/VERIFICATION.txt), [Batch 23](Batch23/VERIFICATION.txt), [Batch 24](Batch24/VERIFICATION.txt), [Batch 25](Batch25/VERIFICATION.txt).
- Individual source correspondence and public prior-formalization screening for the new modules: [Batch 02 source index](Batch02/README.md), [Batch 03 source index](Batch03/README.md), [Batch 04 source index](Batch04/README.md), [Batch 05 source index](Batch05/README.md), [Batch 06 source index](Batch06/README.md), [Batch 07 source index](Batch07/README.md), [Batch 08 source index](Batch08/README.md), [Batch 09 source index](Batch09/README.md), [Batch 10 source index](Batch10/README.md), [Batch 11 source index](Batch11/README.md), [Batch 12 source index](Batch12/README.md), [Batch 13 source index](Batch13/README.md), [Batch 14 source index](Batch14/README.md), [Batch 15 source index](Batch15/README.md), [Batch 16 source index](Batch16/README.md), [Batch 17 source index](Batch17/README.md), [Batch 18 source index](Batch18/README.md), [Batch 19 source index](Batch19/README.md), [Batch 20 source index](Batch20/README.md), [Batch 21 source index](Batch21/README.md), [Batch 22 source index](Batch22/README.md), [Batch 23 source index](Batch23/README.md), [Batch 24 source index](Batch24/README.md), [Batch 25 source index](Batch25/README.md).
- A pinned Lean and Mathlib environment. No `sorry`, user-defined axioms, or `native_decide` in the completed proofs.

<details>
<summary>历史批次详细说明 / Detailed batch history</summary>

## First 20 problems / 首批 20 题

**Screening correction (2026-12-26):** a later exact corpus search found a pre-existing unfinished Lean statement of the main inequality in Austrian2023PreliminaryP1. Our completed proof remains as a learning record but this entry is excluded from the stricter novelty count. The replacement [COMC2026C4b](LeanMathProofs/Batch02/COMC2026C4b.lean) was independently checked and screened. [Batch 01 recheck](Batch02/Batch01NoveltyRecheck.md).

| Area | Lean file | Mathematical result |
|---|---|---|
| Number theory / 数论 | [CJMO2025J1](LeanMathProofs/CJMO2025J1.lean) | Infinitely many cubes in an integral progression |
| Number theory / 数论 | [BMO2025Q1](LeanMathProofs/BMO2025Q1.lean) | Prime-power divisibility ramps |
| Number theory / 数论 | [SwissMO2025N1](LeanMathProofs/SwissMO2025N1.lean) | Complete range of a gcd ratio |
| Number theory / 数论 | [MR2026S728](LeanMathProofs/MR2026S728.lean) | Prime congruences and a cubic inequality |
| Inequalities / 不等式 | [Austrian2023PreliminaryP1](LeanMathProofs/Austrian2023PreliminaryP1.lean) | Square-root product inequality and infinitely many equality cases (prior public Lean statement found; not in screened count) |
| Inequalities / 不等式 | [Austrian2024FinalP1](LeanMathProofs/Austrian2024FinalP1.lean) | Sharp quartic constant and equality |
| Inequalities / 不等式 | [Austrian2025PreliminaryP1](LeanMathProofs/Austrian2025PreliminaryP1.lean) | Strict reciprocal-square inequality |
| Inequalities / 不等式 | [Austrian2026RegionalP1](LeanMathProofs/Austrian2026RegionalP1.lean) | Minimum under a product constraint |
| Inequalities / 不等式 | [Austrian2024JuniorRegionalP1](LeanMathProofs/Austrian2024JuniorRegionalP1.lean) | Sharp reciprocal sum inequality |
| Sequences / 数列 | [COMC2000A2](LeanMathProofs/COMC2000A2.lean) | Alternating sum: unique index |
| Sequences / 数列 | [COMC2018C1](LeanMathProofs/COMC2018C1.lean) | Pentagonal pyramid to triangular prism |
| Sequences / 数列 | [NRICHRationalCycle](LeanMathProofs/NRICHRationalCycle.lean) | Three-periodic rational recurrence |
| Sequences / 数列 | [CSMC2025B3](LeanMathProofs/CSMC2025B3.lean) | Complement convolution sequences |
| Geometry / 几何 | [Euclid2024Q5b](LeanMathProofs/Euclid2024Q5b.lean) | Maximal parabola intercept distance |
| Geometry / 几何 | [Euclid2026Q5b](LeanMathProofs/Euclid2026Q5b.lean) | Square inscribed between parabola and axis |
| Geometry / 几何 | [Euclid2026Q8a](LeanMathProofs/Euclid2026Q8a.lean) | Triangle area from tangent-circle data |
| Geometry / 几何 | [Euclid2026Q9b](LeanMathProofs/Euclid2026Q9b.lean) | At most two isosceles congruence classes |
| Combinatorics / 组合 | [CJMO2026J1](LeanMathProofs/CJMO2026J1.lean) | Minimum distinct integer squares |
| Combinatorics / 组合 | [CJMO2026J3](LeanMathProofs/CJMO2026J3.lean) | Weighted lattice-point cancellation |
| Combinatorics / 组合 | [Euclid2026Q8B](LeanMathProofs/Euclid2026Q8B.lean) | Counting obtuse integral triangles |

## Second batch / 第二批 60 项

See the [full source, proof and screening index](Batch02/README.md). The journal group includes a proved inequality conjecture stated by Christophe Chesneau in 2026; it is not claimed as a peer-reviewed or first-ever result. The axiom studies prove specific consequences only under their stated structural hypotheses.

第二批新增 20 道公开竞赛/题单题、20 条期刊数学命题、20 个专门公理化体系专题。公开检索中定位到已有精确 Lean 证明的候选被排除。

## Third batch / 第三批 60 项

See the [source, proof and lightweight review index](Batch03/README.md). All accepted modules were checked against their source statement, screened against public Lean material, compiled with warnings treated as errors, and audited for proof dependencies.

第三批延续原分类：新题20、期刊命题20、公理体系专题20。仅做必要的轻量审核，不把未经编译或公开已有精确形式化的候选计入。

## Fourth batch / 第四批 60 项

**Later screening update:** the public Lean Workbook Plus entry `lean_workbook_plus_58162` encodes the same power-monotonicity problem (on a closely overlapping domain) as Batch 03 `MarghidanuPowerMonotonicity`. The checked proof remains an honest historical learning record, but that topic is not counted in the stricter public-screening total. See [the correction and replacement](Batch04/PRIOR_ART_UPDATE.md).

[Source, proof and lightweight review index](Batch04/README.md). Each included module receives source correspondence, bounded public novelty screening, strict Lean compilation, dependency auditing and integrated build verification.

## Fifth batch / 第五批 60 项

[Source, proof and lightweight review index](Batch05/README.md). The accepted modules have been individually checked in the pinned environment, screened against public Lean material (including unfinished exact declarations), and built in the combined project. Candidates discovered to overlap with previous public Lean work were replaced rather than counted. The journal group includes a precisely scoped correction to the published reverse direction of Zhang–Xi Theorem 3.8, with a checked counterexample.

第五批继续20道竞赛题、20条期刊命题、20种专门公理体系，逐项轻量审核和严格复验，保守排除已出现的公开精确或近同形式化。

## Sixth batch / 第六批 60 项

[Source, proof and lightweight review index](Batch06/README.md). The 60 selected precise mathematical targets are independently sourced, publicly screened, strictly compiled and integrated. The separately checked errata notes and proof companions are not counted twice. Prior public declarations that overlap the candidate exact proposition were conservatively excluded or replaced.

第六批继续20道公开竞赛题、20条有刊物来源的数学命题及20种专门公理体系。对论文中的确证错误另立勘误目录，明确原命题、反例、修正范围与真实验证。

## Seventh batch / 第七批 60 项

[Source, proof and lightweight review index](Batch07/README.md). This batch adds 20 competition problems, 20 journal-sourced propositions (including published educational-journal problems), and 20 specialized axiomatic-system studies. Exact prior declarations and closely subsumed candidates were excluded, and one uncompleted finite computation was replaced by a fully checked proof. Three separate mathematical corrections are documented; the all-real generalized sigmoid subadditivity claim is disproved by a smooth counterexample and corrected on the same-sign half-lines in a non-strict form.

第七批60项已严格检查，公开查重后保守排除重合候选；独立勘误增加三条，不计入主模块。采用独立表述、精确出处与真实形式化验证依据，不宣称全球首次。

## Eighth batch / 第八批 60 项

[Source, proof and lightweight review index](Batch08/README.md). The 60 accepted modules include 20 competition problems, 20 journal-sourced mathematical propositions, and 20 specialized axiomatic-system studies. Precise prior public declarations and strongly corresponding frameworks were excluded; a non-terminating finite proof attempt was replaced by a complete checked problem. The independent errata directory now includes verified corrections to published Jensen/Mercer inequalities and power-type bounds, alongside a local arithmetic misprint. The seventh-batch remote commit also [passed GitHub's hosted Lean verification](https://github.com/HappySmallHongHong/lean-math-proofs/actions/runs/51926581640); the present batch retains its own actual local verification records.

第八批60项持续采用独立来源、严格编译、公开有界查重，保守排除近同先例与未完成证明。新增独立数学勘误不重复计数。第七批GitHub独立构建已确认成功，本批另有真实本地复验记录。

## Ninth batch / 第九批 60 项

[Sources, proof and lightweight review index](Batch09/README.md). This batch adds 20 competition problems, 20 journal-sourced mathematical propositions and 20 specialized axiomatic-system studies. The strict public screening now totals 500 qualifying candidates; the two prior-overlapping historical learning records remain accessible but are excluded. The separate errata identify and verify scoped corrections; main-module-linked notes are not counted again. The eighth-batch public commit [passed hosted Lean verification](https://github.com/HappySmallHongHong/lean-math-proofs/actions/runs/51930084362).

第九批新增60项，合格候选累计500项。原有两个发现公开重合的学习记录继续保留但不计数。另有独立勘误，严格限定修正的范围，并附实际 Lean 核验。第八批 GitHub 独立验证成功。

## Tenth batch / 第十批 60 项

[Sources, proof and lightweight review index](Batch10/README.md). This batch adds 20 sourced competition problems, 20 journal-sourced mathematical propositions, and 20 specialized axiomatic-system studies. All 60 precise targets have their own source correspondence, bounded public screening and strict verification. The ninth-batch public commit [passed hosted Lean verification](https://github.com/HappySmallHongHong/lean-math-proofs/actions/runs/51933633897). Independent scoped corrections are recorded separately without double counting.

第十批60项，合格候选累计560项；已发现的公开重合学习记录继续保留但不重复计数。各项分别记录实际形式化验证、来源及公开查重范围。第九批 GitHub 独立验证成功。

## Eleventh batch / 第十一批 60 项

[Sources, proof and lightweight review index](Batch11/README.md). Sixty new selected targets, with 20 sourced competition problems, 20 journal-sourced mathematical propositions and 20 specialized axiomatic-system studies. Each has source correspondence, bounded public screening and strict verification. The tenth-batch public commit [passed hosted Lean verification](https://github.com/HappySmallHongHong/lean-math-proofs/actions/runs/51937442003). Corrections are separately indexed without double counting.

第十一批60项，合格候选累计620项；原先查到公开重合的学习记录保留但不计数。各项均记录可复验形式化验证、来源和有界公开查重范围。第十批 GitHub 独立验证成功。独立勘误不重复计数。

## Twelfth batch / 第十二批 60 项

[Sources, proof and lightweight review index](Batch12/README.md). Sixty new independently sourced targets: 20 competition problems, 20 journal-sourced propositions and 20 specialized axiomatic-system studies. Each has bounded public prior-art screening (including unfinished and strong overlapping declarations), source correspondence and actual strict verification. The eleventh-batch public commit [passed hosted Lean verification](https://github.com/HappySmallHongHong/lean-math-proofs/actions/runs/51940822854). The three additional local mathematical corrections are documented separately, with exact counterexamples and Lean-checked repairs; they are not added to the qualifying module count.

第十二批60项，合格候选累计680项。公开查重保守排除已有精确及直接涵盖目标，不保证穷尽公开代码。另增三条独立勘误，累计31条，均非官方作者勘误、不重复计数。保持学生AI辅助学习尝试定位。

## Thirteenth batch / 第十三批 60 项

[Sources, proof and lightweight review index](Batch13/README.md). The sixty new source-specific targets include 20 competition problems, 20 journal-sourced propositions and 20 specialized axiomatic-system studies. The twelfth-batch public commit [passed hosted Lean verification](https://github.com/HappySmallHongHong/lean-math-proofs/actions/runs/51943820462). The evidence includes actual strict Lean checks, source correspondence, bounded prior-art screening (including unfinished statements and stronger directly encompassing results), and four independently checked standalone companions for six local source corrections. Corrections are not included in the main count.

第十三批60项，合格候选累计740项。审查范围为有界公开Lean语料和索引，不宣称全球首次。新收录6条独立勘误，累计37条；四个伴随证明不重复计数，其中工作论文的错误明确标注版本。

## Fourteenth batch / 第十四批 60 项

[Sources, proofs and light review](Batch14/README.md). The 60 new source-specific mathematical targets are supported by actual individual strict Lean checks, bounded public prior-art searches, source correspondence and the complete integrated build. The thirteenth-batch public commit [passed hosted Lean verification](https://github.com/HappySmallHongHong/lean-math-proofs/actions/runs/51946829707). Three late overlapping framework candidates were removed rather than counted; the related Marcus correction is recorded independently. Four new independently checked local corrections are indexed in Errata (41 notes, 31 standalone companions overall).

第十四批60项完成，合格候选累计800项。严查公开精确/近同形式化，不宣称全球首次。新增4条独立勘误（累计41条），不计入主项。

## Fifteenth batch / 第十五批 60 项

[Sources, proofs and light review](Batch15/README.md). The 60 new source-specific mathematical targets are supported by individual strict Lean checks, bounded public prior-art searches, source correspondence and the complete integrated build. The fourteenth-batch public commit [passed hosted Lean verification](https://github.com/HappySmallHongHong/lean-math-proofs/actions/runs/51951152732). Five independently checked local correction notes (three standalone companions and two linked main proofs) are indexed separately and not counted twice. The initial cold baseline build encountered a memory-related process termination in an unchanged historical module; rerunning the exact original source succeeded, as did the final integrated build.

第十五批60项完成，合格候选累计860项。保守排除公开精确或近同形式化，不宣称全球首次。新增5条独立勘误，累计46条、34独立伴随，不重复计数。

## Sixteenth batch / 第十六批 60 项

[Sources, proofs and light review](Batch16/README.md). The 60 new source-specific mathematical targets are supported by individual strict Lean checks, bounded public prior-art searches, source correspondence and the complete integrated build. The fifteenth-batch public commit [passed hosted Lean verification](https://github.com/HappySmallHongHong/lean-math-proofs/actions/runs/51955695910). Five separately documented local corrections (four standalone companions and one linked main module) are not counted twice.

第十六批60项完成，合格候选累计920项；完整总清单及自动一致性检查已纳入仓库。保守排除公开精确或近同形式化，不宣称全球首次。新增5条局部勘误，累计51条、38个独立伴随证明，不重复计数。

## Seventeenth batch / 第十七批 60 项

[Sources, proofs and light review](Batch17/README.md). All 60 additions received strict individual checks and bounded public prior-formalization screening and the integrated build succeeded. A source-overlapping contest problem and a previously included analytic proposition were replaced rather than counted. The cumulative catalogue, source/erratum records, and new repository-maintenance documents support future nonduplicating batches.

第十七批60项完成，合格候选累计980项。增加检索脚本、贡献规范、发布与恢复验收清单；独立勘误不计入主项。

## Eighteenth batch / 第十八批 60 项

[Sources, proofs and light review](Batch18/README.md). The new 60 source-specific mathematical targets received strict checking, independent lightweight review and bounded public screening, with exact or directly overlapping public targets conservatively excluded. The integrated build was actually rerun after a cold-cache resource termination on an unchanged historical module. Two separate local corrections are documented independently and not counted as new main items.

第十八批60项完成，合格候选累计1040项；累计清单、查重规范与独立勘误同步更新，不宣称全球首次。

## Nineteenth batch / 第十九批 60 项

[Sources, proofs and light review](Batch19/README.md). The 60 additions were independently screened, strictly checked and integrated, with overlapping FGM, Bibi scalar and earlier-archive denominator cases conservatively excluded. Separate local corrections are indexed independently and not counted as additional main modules. The new mathematics topic index is maintained alongside the cumulative catalogue.

第十九批60项完成，合格候选累计1100项。按主题及来源分类同步更新；公开查重有范围，不宣称全球首次。

## Twentieth batch / 第二十批 60 项

[Sources, proofs and light review](Batch20/README.md). 60 additions were individually strictly checked, source and public overlap screened, and included in the integrated build. The exact official sphere/cone solution includes the degenerate endpoint alongside the nondegenerate intersection. Three separate verified local publication corrections are indexed in Errata.

第二十批60项完成，合格候选累计1160项；分类与总清单同步更新，三条独立勘误不重复计数。

</details>

## Batch 21 / 第二十一批

[Source, proof and independent review index](Batch21/README.md): 20 contest problems, 20 journal mathematical propositions, 20 specialized axiomatic-system studies. The exact earlier Egghe overlap was excluded and replaced with a distinct Krippendorff binary coefficient study; three verified additional journal-problem candidates are kept in a separate reserve and not counted. Three source-local corrections independently checked and not counted as main modules. Cumulative 1222 checked main modules / 1220 qualifying.

第二十一批60项实际严格编译及独立轻审通过，整仓4104项构建成功；依实际集成验证记录交付。三条独立勘误不重复计数。

## Batch 22 / 第二十二批

[Source, formal proof and review index](Batch22/README.md): 20 contest problems, 20 journal propositions and 20 specialized structural studies. Excluded direct Mathlib and StatLean matches and verified replacements. One independent source-local correction is not counted in the main 60. The exact source staging tree passed [hosted integrated verification](https://github.com/HappySmallHongHong/lean-math-proofs/actions/runs/52090975005) (4164 build jobs and strict standalone errata). All 60 new modules and one separate erratum had already passed individual strict checks. Cumulative 1282 main modules / 1280 qualifying; 71 correction notes, 57 standalone companions.

第二十二批60项逐文件严格编译及独立轻审通过，确切远端分支完成4164项构建及独立勘误检查。公理依赖记录见本批验证文档；新勘误单列不重复计数。

## Batch 23 / 第二十三批

[Source, proof and independent review index](Batch23/README.md): 20 competition problems, 20 journal mathematical propositions and 20 specialized structure/model studies, all individual strict checks and independent light review passed. Two independent source-local text/table corrections not in main count. Direct public Fowlkes–Mallows prior excluded, and prior public unproved ATLAS statements openly credited. The exact source staging commit passed [hosted integrated verification](https://github.com/HappySmallHongHong/lean-math-proofs/actions/runs/52099402439) (4224 build jobs; 59 strict standalone errata, 254 axiom reports). All 60 new main files and two separate corrections also passed independent strict per-file verification. Cumulative 1342 main / 1340 qualifying; 73 correction notes, 59 standalone companions.

## Batch 24 / 第二十四批

[Source, proof and independent review index](Batch24/README.md): 20 competition problems, 20 journal mathematical propositions, 20 specialized mathematical framework studies; 60 individually strict-checked main modules, one separate local correction, independent light review. Cumulative 1402 main modules / 1400 qualifying records; 74 correction notes and 60 standalone companions. The exact source staging commit passed [hosted integrated verification](https://github.com/HappySmallHongHong/lean-math-proofs/actions/runs/52119984957) (4294 build jobs; all 60 strict standalone errata, 258 direct axiom reports). Batch 23 integrated verification and public main CI also passed. All new source files passed separate strict checks and independent light review.

## Batch 25 / 第二十五批

[Source, proof and independent review index](Batch25/README.md): 20 competition problems, 20 journal results, 20 specialized mathematical framework studies; 60 individually strict-checked main modules, and one known Coons display typo independently Lean-verified as a separate uncounted companion. Root exact independent replay of 61 files passed with 160 standard/no-axiom reports. Cumulative 1462 main modules / 1460 qualifying records; 75 correction notes and 61 standalone companions. **Exact whole-source hosted integrated verification passed**: [hosted run 52135980121](https://github.com/HappySmallHongHong/lean-math-proofs/actions/runs/52135980121) at `628cbbd50addb6405b9c5968af2fc484e57cbfae`, including aggregate build and all 61 standalone errata. This records exact staging-source verification, not a claim of a later main-branch run. The public B24 QualityAudit auxiliary record is preserved and is outside both counts; all old Lean sources unchanged.

## Independently checked errata / 独立论文勘误

See [Errata](Errata/README.md) for source-specific corrections, checked counterexamples, precise corrected statements and Lean proofs. These notes are independent observations, not official author-issued errata. No correction is counted twice.

## Project maintenance / 项目维护

- [Contribution and source-screening guide](CONTRIBUTING.md)
- [Release and recovery checklist](RELEASE_CHECKLIST.md)
- [Catalogue](CATALOG.md) and `python3 search_catalog.py <term>` to search accepted modules and past exclusions.

## Related project / 关联项目

[Lean Physics Proofs](https://github.com/HappySmallHongHong/lean-physics-proofs) is a separate physics formalization project; its conditional ideal-model deductions and specific source corrections are not included in this mathematical proof count.

## License and attribution / 开源许可与来源声明

The original project contributions, to the extent the contributors own licensable rights in them, are made available under [Apache License 2.0](LICENSE). See [NOTICE](NOTICE) for dependency and third-party attribution. This license does **not** relicense the underlying mathematical literature, competition publications, or other third-party material, and we do not claim ownership of mathematical facts or of uncopyrightable AI-generated content.

The Lean encodings, proofs and documentation are AI-generated or AI-assisted, reviewed through the documented checks. Each source is attributed using its official publication, problem number or DOI/page when available. Mathematical claims are restated in new formal notation or concise independent language rather than reproducing extended source prose, figures, or original documents. Lean 4 and Mathlib remain under their own licenses; see [Mathlib citation guidance](https://leanprover-community.github.io/cite.html). Please report source, license, or mathematical correspondence concerns via the repository issue tracker.

本项目有权授权的原创形式化源码及文档使用 Apache-2.0（[许可证](LICENSE)、[来源声明](NOTICE)）。许可证不涵盖论文、试卷、插图及第三方材料的著作权，也不主张对数学事实或不受著作权保护的AI生成内容拥有独占权。项目使用 AI 辅助形式化与调试，并记录实际验证及出处。我们保留原作者归属、尽量采用独立数学表述；如发现来源、许可或题意问题，欢迎在仓库提出。

## Reproduce

Install [Lean via elan](https://lean-lang.org/), then from the repository root:

```sh
lake update
lake exe cache get
lake build
bash check.sh
```

Lean version: `leanprover/lean4:v4.19.0`. Mathlib is pinned at commit `c44e0c8ee63ca166450922a373c7409c5d26b00b`. The theorem audit checks every file individually and prints axiom dependencies. For all accepted proofs the only permitted dependencies are the standard logical axioms `propext`, `Classical.choice`, and `Quot.sound` (or a subset). Finite problems may use Lean's kernel-checked `decide`.

GitHub Actions provides a separate [hosted verification workflow](https://github.com/HappySmallHongHong/lean-math-proofs/actions/workflows/lean.yml) whenever the aggregate library is updated. It builds the pinned project and strictly checks standalone errata; the full per-module audit is also available via manual dispatch. The run history, not the presence of the workflow, establishes whether a hosted run succeeded. Local audit records remain the primary batch verification evidence. The workflow uses standard public-repository runners and does not require secrets or write permissions.

## 中文说明

这是一个由大学本科生发起的个人学习项目，尝试把公开竞赛题、数学问题改写成 Lean 4 的严格形式化证明。源码由 AI 辅助编写与调试，同时记录题源、自然语言说明和实际机器验证结果。

**免责声明：** 本仓库仅用于学习和探索，不代表经过同行评审的学术成果，不宣称数学原创突破，也不宣称全球首次形式化。符合筛选条件的项目未检索到直接等价且已完成的既有公开 Lean 证明；已发现的公开未证明陈述及仅有目录记录的情况均按实际证据注明。公开检索并不穷尽所有资料，不主张首次陈述或首次形式化。Lean 检查通过表明形式化后的精确定理成立，不能自动保证原题与形式化表述不存在偏差。欢迎独立复核并提出错误或改进意见。题目及相关数学思想归原作者或发布机构，形式化过程使用 AI 辅助。

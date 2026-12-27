# Cumulative proof catalogue / 累计形式化总清单

The machine-readable [CATALOG.csv](CATALOG.csv) is the master register of all main Lean modules. It contains one row per actual file, not one row per helper theorem. Historical checked modules with an overlapping public prior statement remain documented and excluded from the stricter count. Separately checked corrections are indexed in [Errata](Errata/README.md).

## Current verified baseline / 当前已核验基线

Batch 01–24: **1402** actual main modules, **1400** qualifying candidates under bounded public prior-formalization screening, **2** historical excluded records. All 1402 source SHA-256 hashes agree with their recorded batch verification hashes; all 1402 have specific primary-source records and formal targets, and all are included in the aggregate import. Batch 24 contributes 60 strict individually checked main modules and 1 separate independently checked local correction; Batch 24 exact-source whole integration and strict standalone errata passed [run 52119984957](https://github.com/HappySmallHongHong/lean-math-proofs/actions/runs/52119984957); Batch 23 final evidence incorporated and public main CI passed [run 52115895237](https://github.com/HappySmallHongHong/lean-math-proofs/actions/runs/52115895237). Cumulative correction index: 74 entries, 60 standalone companions. These are not counted twice.

| Category | Actual modules |
|---|---:|
| Competition / published problems | 480 |
| Journal mathematical propositions | 460 |
| Specialized axiomatic-system studies | 460 |
| Replacement modules after stricter rescreen | 2 |
| All main modules | 1402 |

The two replaced historical learning records are excluded from the qualifying count, so the two replacements do not double-count a target. The ordinary category counts include these historical checked files. See [previous recheck](Batch02/Batch01NoveltyRecheck.md) and [Batch 04 update](Batch04/PRIOR_ART_UPDATE.md).

## Retrospective metadata repair / 历史资料补齐

[HistoricalAudit](HistoricalAudit/AUDIT_SUMMARY.md) preserves the independently checked original source mapping and declaration-header extraction. 43 formerly README-only source records receive exact supplement pointers; 106 formerly empty mathematical targets are recovered from actual declarations. The deterministic catalogue generator applies these supplements only to missing fields, never overwrites explicit prior data, and preserves all 1162 original proof hashes and 1160 counted candidates. This does not claim a new exhaustive public prior-art search for earlier work.

## How the register is used / 用法

Run `python3 search_catalog.py "source phrase"` to search both the register and historical source/exclusion documents. See the [contribution guide](CONTRIBUTING.md) and [release and recovery checklist](RELEASE_CHECKLIST.md).

- Search module name, aliases, source links, source labels, mathematical target, batch and audited declaration names before selecting the next problem.
- Inspect source-record links and each batch's public-screen/excluded documents, not only module names. A different name is not proof of a different mathematical statement.
- Each row includes the source correspondence, exact Lean file path, current SHA256, historical verification record and whether the module is counted. Where a source record is shared, the register links the batch index rather than inventing a precise citation.
- After final strict checks and writing the new batch verification report, run:

```bash
python3 generate_catalog.py .
python3 generate_catalog.py . --check
```

The `--check` guard confirms that catalogue bytes match a deterministic regeneration, unique module names and paths, aggregate imports cover exactly the main source files, per-file SHA256 matches recorded proof verification, and primary-source URLs, exact source labels, direct source records and formal-target descriptions are present. It does **not** establish semantic novelty, source fidelity, or a new proof; these require source review, public prior-art screening and actual Lean compilation. The CI workflow runs the catalogue guard.

## Exclusion and correction trail / 排除与勘误记录

- [First-batch recheck](Batch02/Batch01NoveltyRecheck.md)
- [Batch 04 prior-art update](Batch04/PRIOR_ART_UPDATE.md)
- [Batch 02](Batch02/excluded.md), [Batch 03](Batch03/axiom-excluded.md), [Batch 04](Batch04/axiom-excluded.md), [Batch 05](Batch05/axiom-excluded.md), [Batch 06](Batch06/axiom-excluded.md), [Batch 08](Batch08/axiom-excluded.md), [Batch 09](Batch09/axiom-excluded.md), [Batch 10](Batch10/axiom-excluded.md), [Batch 11](Batch11/axiom-excluded.md), [Batch 12](Batch12/axiom-excluded.md), [Batch 13](Batch13/axiom-excluded.md), [Batch 14](Batch14/axiom-excluded.md), [Batch 15 source index](Batch15/README.md) [Batch 16 source index](Batch16/README.md), [Batch 17 source index](Batch17/README.md), [Batch 18 source index](Batch18/README.md), [Batch 19 source index](Batch19/README.md), [Batch 20 source index](Batch20/README.md), [Batch 21 source index](Batch21/README.md), [Batch 22 source index](Batch22/README.md), and [Batch 23 source index](Batch23/README.md) retain relevant exclusion records, with additional exclusions in group-specific source/screening docs.
- [All independently checked local source corrections](Errata/README.md), separate from the 1400.

For each subsequent batch, regenerate this index and catalogue, add new exclusions with identifier/alias and rationale, and keep the proof/source/verification record immutable for earlier checked versions. Bounded public searches are not a universal guarantee of no duplicate or proof of priority. Private repositories are not searched.

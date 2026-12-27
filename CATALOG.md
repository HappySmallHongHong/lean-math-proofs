# Cumulative proof catalogue / 累计形式化总清单

The machine-readable [CATALOG.csv](CATALOG.csv) is the master register of all main Lean modules. It contains one row per actual file, not one row per helper theorem. Historical checked modules with an overlapping public prior statement remain documented and excluded from the stricter count. Separately checked corrections are indexed in [Errata](Errata/README.md).

## Current verified baseline / 当前基线

Batch 01–19: **1102** actual main modules, **1100** qualifying candidates under bounded public prior-formalization screening, **2** historical excluded records. All 1102 source SHA-256 hashes agree with their recorded batch verification hashes; all 1102 have primary-source links, and all are included in the aggregate import. Batch 19 contributes 60 main modules and 7 separate locally checked corrections (6 standalone Lean companions, 1 linked main proof). Cumulative correction index: 64 entries, 50 standalone companions. These are not counted twice.

| Category | Actual modules |
|---|---:|
| Competition / published problems | 380 |
| Journal mathematical propositions | 360 |
| Specialized axiomatic-system studies | 360 |
| Replacement modules after stricter rescreen | 2 |
| All main modules | 1102 |

The two replaced historical learning records are excluded from the qualifying count, so the two replacements do not double-count a target. The ordinary category counts include these historical checked files. See [previous recheck](Batch02/Batch01NoveltyRecheck.md) and [Batch 04 update](Batch04/PRIOR_ART_UPDATE.md).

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

The `--check` guard confirms that catalogue bytes match a deterministic regeneration, unique module names and paths, aggregate imports cover exactly the main source files, per-file SHA256 matches recorded proof verification, and primary-source URLs are present. It does **not** establish semantic novelty, source fidelity, or a new proof; these require source review, public prior-art screening and actual Lean compilation. The CI workflow runs the catalogue guard.

## Exclusion and correction trail / 排除与勘误记录

- [First-batch recheck](Batch02/Batch01NoveltyRecheck.md)
- [Batch 04 prior-art update](Batch04/PRIOR_ART_UPDATE.md)
- [Batch 02](Batch02/excluded.md), [Batch 03](Batch03/axiom-excluded.md), [Batch 04](Batch04/axiom-excluded.md), [Batch 05](Batch05/axiom-excluded.md), [Batch 06](Batch06/axiom-excluded.md), [Batch 08](Batch08/axiom-excluded.md), [Batch 09](Batch09/axiom-excluded.md), [Batch 10](Batch10/axiom-excluded.md), [Batch 11](Batch11/axiom-excluded.md), [Batch 12](Batch12/axiom-excluded.md), [Batch 13](Batch13/axiom-excluded.md), [Batch 14](Batch14/axiom-excluded.md), [Batch 15 source index](Batch15/README.md) [Batch 16 source index](Batch16/README.md), [Batch 17 source index](Batch17/README.md), and [Batch 18 source index](Batch18/README.md) retain relevant exclusion records, with additional exclusions in group-specific source/screening docs.
- [All independently checked local source corrections](Errata/README.md), separate from the 1100.

For each subsequent batch, regenerate this index and catalogue, add new exclusions with identifier/alias and rationale, and keep the proof/source/verification record immutable for earlier checked versions. Bounded public searches are not a universal guarantee of no duplicate or proof of priority. Private repositories are not searched.

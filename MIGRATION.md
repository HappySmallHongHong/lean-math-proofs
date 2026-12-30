# Continuous-number migration / 连续编号迁移

The public project now has one unique continuous number per main source; the range folder and numeric module identifier encode that number directly:

- Number 1: LeanMathProofs/Range0001_0050/N0001.lean, namespace LeanMathProofs.Range0001_0050.N0001.
- Number 1498: LeanMathProofs/Range1451_1500/N1498.lean, namespace LeanMathProofs.Range1451_1500.N1498.
- Standalone correction proof identifiers C0001–C0066 and auxiliary Q0001 are separate from main numbering and never increase the main count.

The migration modified file paths, namespace identifiers, explicitly known internal imports and qualified references, and two prose-comment cross-references. It did not change mathematical expressions, assumptions, original proof tactics or source-specific count policy. Namespace names that were previously reused are now unique. A reversible private mapping was checked against all 1,585 original source files and the aggregate: exact inverse replay reconstructed all original bytes.

The earlier complete release was retained privately with its immutable raw compiler logs, original source documents, old-to-new mapping, and SHA-256 lock. Its archive digest is c569b0f21341efc127308b3460da73d0dd311627c0914cb5a20b27498295c2aa. The current public folder structure is genuinely migrated; original source/verification prose retained in [evidence records](Evidence/README.md) is explicitly historical, not an alternative numbering navigation or current raw compiler evidence. Actual current raw compiler stdout/stderr is stored unmodified in the [verification directory](Verification/README.md). This distinction preserves epistemic integrity.

Renumbering is a technical reorganization and recompilation of the earlier source inventory, not a claim of new mathematics or an increase in prior-art screening novelty. The two previously excluded records remain excluded.

Postmigration correction: subsequent [retrospective overlap review](Evidence/Records/R0323.md) identified four additional valid but overlapping mathematical-core records. All six excluded records retain their original numbering, source and strict logs; four distinct replacements use new continuous numbers.

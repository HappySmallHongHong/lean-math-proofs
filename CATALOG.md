# Numbered master catalogue / 唯一总清单

[CATALOG.csv](CATALOG.csv) is the current verified per-module register, in ascending continuous number. It derives from [source records](SOURCE_RECORDS.csv), [source manifest](SOURCE_MANIFEST.json), and [fresh verification manifest](Verification/MANIFEST.csv). Each row retains title, category, mathematical scope, original source URLs, historical or current screening status, exact source SHA, current numbered Lean path and raw compiler log SHA. Six historical checked-but-excluded records (including four reclassified by the [retrospective review](Evidence/Records/R0323.md)) are not part of the qualifying count.

Use python3 search_catalog.py followed by terms (source title, author, aliases, mathematical structure or exact identifier), then examine the evidence records (including exclusions). Literal search alone is not a proof of novelty.

Run python3 generate_catalog.py . --check to verify exact catalogue bytes, all numbered paths, aggregate import coverage, current source/log hashes and the distributed axiom allowlist. Run python3 generate_topics.py . --check and python3 generate_numbered.py --check for navigation. Kernel checks in check.sh are separate from catalogue metadata checks.

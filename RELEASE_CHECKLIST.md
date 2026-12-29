# Release checklist / 发布检查清单

- Select source-specific targets with primary source and past/cross-public similarity screen, including exclusions; do not count unresolved/overlapping targets.
- Assign continuous number, range folder and namespace; preserve prior exact identities and no double-counting.
- Independently verify source correspondence and compile each numbered source strictly. Preserve raw compiler output, source SHA, log SHA and actual exit code; permit only standard Lean axioms.
- Fresh aggregate build of every accepted main module, plus standalone correction and auxiliary checks; record exact toolchain and actual result.
- Update source manifest, source correspondence table, current verification manifest, master catalogue, topic directory and numbered guide deterministically.
- Archive original source, old-to-new map (when migrating), raw evidence, release manifest and source digests. Old checks remain historical, never overwritten by synthetic output.
- Stage isolated branch; verify complete published tree against intended exact file manifest (including deleted obsolete paths), then ordinary PR. No forced push/history rewrite. Verify hosted CI for the exact main commit before claiming published verification.

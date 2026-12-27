# B24 Journal proof collection

20 independently authored Lean 4.19.0 modules, Mathlib pinned commit c44e0c8ee63ca166450922a373c7409c5d26b00b. The source article, scope, proof idea, and public prior screen are documented in SOURCES.csv and SOURCE_NOTES.md.

This is an exploratory student project. It is not a claim of original mathematical results or globally first formalization. Several exact or related results were publicly stated as theorem_wanted in Deicyde/atlas-lean commit 035e1808; these are credited and distinguished from completed proofs. Lexical and indexed web searches are necessarily bounded. Source PDFs not redistributed. Only actual typed theorems count; partial source scopes are clearly disclosed.

To reproduce in pinned environment: lake env lean -DwarningAsError=true /path/to/modules/FILE.lean. Logs show every public audit declaration. No sorry/admit/custom axioms/native_decide. Foundational assumptions limited to propext, Classical.choice and Quot.sound.

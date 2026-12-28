# Lean 4 mathematical frameworks — Batch 25 group

A student-led exploration of mathematical formalization, with independently authored Lean specializations of source definitions/results. This is not a new mathematical discovery or a claim of first formalization. Sources are cited precisely; see SOURCES.md and PUBLIC_SCREEN.md for exact scope and bounded checks. No custom axioms, incomplete proofs, or source-paper error claims are included. Each module includes at least one concrete witness or contrast. The formalized assumptions are ordinary theorem hypotheses, not new Lean axioms.

Toolchain: Lean 4.19.0, mathlib commit c44e0c8ee63ca166450922a373c7409c5d26b00b. Strict compilation uses lake env lean -DwarningAsError=true case-file. All named theorems are audited with #print axioms. The only permitted foundational dependencies are Lean/mathlib's standard propext, Classical.choice, Quot.sound. No native_decide trust expansion.

The repository integration is deliberately not performed in this group. Modules use Batch25.* namespaces and can be placed into LeanMathProofs/Batch25/ by the parent workflow. The group is an independent staged artifact, not a claim about GitHub sync.

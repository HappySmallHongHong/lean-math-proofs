import Mathlib.Tactic

namespace LeanMathProofs.Range1401_1450.N1450
/-! UKMT Junior Mathematical Olympiad 2023 B6. Five circles in the official diagram: four vertices of a square with cyclic edges and one extra vertex joined only to lower-right corner; three labeled colors.
Official problem: https://ukmt.org.uk/wp-content/uploads/2023/08/Junior-Mathematical-Olympiad-2023-Paper-2.pdf#page=3 -/
def proper (f : Fin 5 → Fin 3) : Prop :=
    f 0≠f 1 ∧ f 1≠f 2 ∧ f 2≠f 3 ∧ f 3≠f 0 ∧ f 2≠f 4
instance (f : Fin 5 → Fin 3) : Decidable (proper f) := by unfold proper; infer_instance
def colorings : Finset (Fin 5 → Fin 3) := Finset.univ.filter proper
theorem membership (f : Fin 5 → Fin 3) : f∈colorings ↔ proper f := by simp [colorings]
set_option maxRecDepth 100000 in
theorem count : colorings.card=36 := by decide
theorem sanity : proper (![0,1,0,1,2] : Fin 5→Fin 3) ∧ ¬proper (fun _=>0) := by decide
#print axioms membership
#print axioms count
#print axioms sanity
end LeanMathProofs.Range1401_1450.N1450

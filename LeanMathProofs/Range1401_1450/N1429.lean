import Mathlib

open scoped BigOperators

noncomputable section

namespace LeanMathProofs.Range1401_1450.N1429

def starFive (f : Fin 5 → Fin 4) : Prop :=
  ∀ i, f i ≠ f (i+1) ∧ (f i ≠ f (i+2) ∨ f (i+1) ≠ f (i+3))
def starThree (f : Fin 5 → Fin 3) : Prop :=
  ∀ i, f i ≠ f (i+1) ∧ (f i ≠ f (i+2) ∨ f (i+1) ≠ f (i+3))

 theorem no_three_colors : ¬ ∃ f : Fin 5 → Fin 3, starThree f := by
  rintro ⟨f,h⟩
  have h0 : f 0 ≠ f 1 ∧ (f 0 ≠ f 2 ∨ f 1 ≠ f 3) := h 0
  have h1 : f 1 ≠ f 2 ∧ (f 1 ≠ f 3 ∨ f 2 ≠ f 4) := h 1
  have h2 : f 2 ≠ f 3 ∧ (f 2 ≠ f 4 ∨ f 3 ≠ f 0) := h 2
  have h3 : f 3 ≠ f 4 ∧ (f 3 ≠ f 0 ∨ f 4 ≠ f 1) := h 3
  have h4 : f 4 ≠ f 0 ∧ (f 4 ≠ f 1 ∨ f 0 ≠ f 2) := h 4
  simp only [ne_eq, Fin.ext_iff] at h0 h1 h2 h3 h4
  have b0 := (f 0).isLt
  have b1 := (f 1).isLt
  have b2 := (f 2).isLt
  have b3 := (f 3).isLt
  have b4 := (f 4).isLt
  omega

 theorem four_colors : ∃ f : Fin 5 → Fin 4, starFive f := by
  refine ⟨![0,1,2,0,3], ?_⟩
  simp only [starThree, starFive]
  decide

#print axioms no_three_colors
#print axioms four_colors

end LeanMathProofs.Range1401_1450.N1429

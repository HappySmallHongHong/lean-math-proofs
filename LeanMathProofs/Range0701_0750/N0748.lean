import Mathlib.Tactic
namespace LeanMathProofs.Range0701_0750.N0748
/-- Shared-coordinate property for any student set and arbitrary grade types. -/
theorem uniform {S A B : Type*} (g : S→A) (h : S→B)
    (pairs : ∀ i j, g i=g j ∨ h i=h j) :
    (∀ i j, g i=g j) ∨ (∀ i j, h i=h j) := by
  classical
  by_cases hg : ∀ i j, g i=g j
  · exact Or.inl hg
  · right
    push_neg at hg
    obtain ⟨a,b,hab⟩ := hg
    have hab' := (pairs a b).resolve_left hab
    have H : ∀ i, h i=h a := by
      intro i
      by_cases hi : g i=g a
      · have hi' : g i≠g b := by intro e; exact hab (hi.symm.trans e)
        exact ((pairs i b).resolve_left hi').trans hab'.symm
      · exact (pairs i a).resolve_left hi
    intro i j
    exact (H i).trans (H j).symm
#print axioms uniform
end LeanMathProofs.Range0701_0750.N0748

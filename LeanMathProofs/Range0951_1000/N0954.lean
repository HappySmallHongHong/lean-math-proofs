import Mathlib.Tactic
/-! Andy Liu, Heaven and Earth, Mathematics Competitions 25(2) (2012), Earthly P5.
Venn atom counts for three lists of 100 distinct words apiece. -/
namespace LeanMathProofs.Range0951_1000.N0954
def Fits (a b c ab ac bc abc : ℕ) : Prop :=
  a+ab+ac+abc=100 ∧ b+ab+bc+abc=100 ∧ c+ac+bc+abc=100 ∧ a=61 ∧ b=80
theorem lower (a b c ab ac bc abc : ℕ) (h : Fits a b c ab ac bc abc) : 41≤c := by
  unfold Fits at h
  omega
theorem attained : Fits 61 80 41 0 39 20 0 := by unfold Fits; decide
theorem least : IsLeast {c : ℕ | ∃ a b ab ac bc abc, Fits a b c ab ac bc abc} 41 := by
  refine ⟨⟨61,80,0,39,20,0,attained⟩, ?_⟩
  rintro c ⟨a,b,ab,ac,bc,abc,h⟩
  exact lower a b c ab ac bc abc h
#print axioms lower
#print axioms attained
#print axioms least
end LeanMathProofs.Range0951_1000.N0954

import Mathlib.Tactic
namespace LeanMathProofs.Range0701_0750.N0749
def valid (a b c d e f g h i S : ℤ) : Prop :=
  1+a+b+2=S ∧ c+4+5+d=S ∧ e+6+7+f=S ∧ 3+g+h+i=S ∧
  1+c+e+3=S ∧ a+4+6+g=S ∧ b+5+7+h=S ∧ 2+d+f+i=S
theorem unique_corner (a b c d e f g h i S : ℤ) (H : valid a b c d e f g h i S) : i=16 := by
  unfold valid at H
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩ := H
  omega
theorem only_corner : ∃ a b c d e f g h A B C D E F G H S T : ℤ,
    valid a b c d e f g h 16 S ∧ valid A B C D E F G H 16 T ∧
    a≠A ∧ b≠B ∧ c≠C ∧ d≠D ∧ e≠E ∧ f≠F ∧ g≠G ∧ h≠H := by
  exact ⟨1,16,4,7,12,-5,9,-8,6,21,9,12,17,0,14,-3,20,30,by norm_num [valid]⟩
#print axioms unique_corner
#print axioms only_corner
end LeanMathProofs.Range0701_0750.N0749

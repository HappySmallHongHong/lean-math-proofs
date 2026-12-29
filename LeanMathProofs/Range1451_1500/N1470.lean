import Mathlib

namespace LeanMathProofs.Range1451_1500.N1470

-- Diagram vertices named as in the source; constraints follow all ten straight lines.
def grid (a b c d e f g h i k : ℤ) : Prop :=
    a+g+k=15 ∧ k+i+c=15 ∧ a+b+c=15 ∧ k+e+b=15 ∧
    g+h+e=15 ∧ a+f+e=15 ∧ e+d+c=15 ∧ h+f+b=15 ∧ e+i=15 ∧ b+d=15

theorem e_always_five (a b c d e f g h i k : ℤ) (hg : grid a b c d e f g h i k) :
    e=5 := by
  rcases hg with ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩
  omega

theorem formulas_for_b_c (a b c d e f g h i : ℤ) (hg : grid a b c d e f g h i 2) :
    b=2*e-2 ∧ c=e-2 := by
  rcases hg with ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩
  omega

theorem unique_numbers (a b c d f g h i : ℤ) :
    grid a b c d 5 f g h i 2 ↔
    (a=4 ∧ b=8 ∧ c=3 ∧ d=7 ∧ f=6 ∧ g=9 ∧ h=1 ∧ i=10) := by
  constructor
  · rintro ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10⟩
    omega
  · rintro ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩; norm_num [grid]

#print axioms e_always_five
#print axioms formulas_for_b_c
#print axioms unique_numbers

end LeanMathProofs.Range1451_1500.N1470

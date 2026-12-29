import Mathlib

namespace LeanMathProofs.Range1451_1500.N1477

def piotr (a b c d e f g h i : ℝ) : Prop :=
  a+c=2*b ∧ d+f=2*e ∧ g+i=2*h ∧
  a+g=2*d ∧ b+h=2*e ∧ c+i=2*f ∧
  a+i=2*e ∧ c+g=2*e

theorem grid_a (b e f g h i : ℝ) :
    piotr 3 b 19 8 e f g h i ↔
    b=11 ∧ e=16 ∧ f=24 ∧ g=13 ∧ h=21 ∧ i=29 := by
  constructor
  · rintro ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩
    exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith,by linarith⟩
  · rintro ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩; norm_num [piotr]

theorem grid_b (x b c e g h i : ℝ) (hp : piotr x b c 5 e 23 g h i) :
    x+b+c+5+e+23+g+h+i=126 := by
  rcases hp with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩
  linarith

theorem grid_b_witness : piotr 2 11 20 5 14 23 8 17 26 := by
  norm_num [piotr]

theorem grid_c (x c e y g h : ℝ) (hp : piotr x 7 c 9 e y g h 20) :
    x=4 ∧ y=15 := by
  rcases hp with ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩
  exact ⟨by linarith,by linarith⟩

theorem grid_c_witness : piotr 4 7 10 9 12 15 14 17 20 := by
  norm_num [piotr]

#print axioms grid_a
#print axioms grid_b
#print axioms grid_b_witness
#print axioms grid_c
#print axioms grid_c_witness
end LeanMathProofs.Range1451_1500.N1477

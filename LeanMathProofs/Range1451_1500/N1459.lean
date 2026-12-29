import Mathlib.Tactic

namespace LeanMathProofs.Range1451_1500.N1459
/-! UKMT Junior Mathematical Olympiad 2026 Q3. Two piles x,y of coins; first transfer3 from y to x then half of x to y; reverse roles next night; exact integral half transfers and final original counts.
Official problem: https://ukmt.org.uk/wp-content/uploads/2026/06/JMO_Paper_2026-2.pdf#page=2 -/
def returns (x y : ℤ) : Prop :=
  ∃ a b : ℤ, 3≤y ∧ 0≤x ∧ 0≤a ∧ 2*a=x+3 ∧ 3≤a ∧
    0≤b ∧ 2*b=(y-3+a)+3 ∧ a-3+b=x ∧ b=y
theorem classify (x y : ℤ) :
    returns x y ↔ 3≤y ∧ x=2*y-3 := by
  constructor
  · rintro ⟨a,b,h1,h2,h3,h4,h5,h6,h7,h8,h9⟩
    omega
  · rintro ⟨hy,rfl⟩
    exact ⟨y,y,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩
theorem total (x y : ℤ) (h : returns x y) : (3:ℤ)∣x+y := by
  have hh := (classify x y).1 h
  exact ⟨y-1,by omega⟩
theorem sanity : returns 3 3 ∧ ¬returns 4 3 := by rw [classify,classify]; norm_num
#print axioms classify
#print axioms total
#print axioms sanity
end LeanMathProofs.Range1451_1500.N1459

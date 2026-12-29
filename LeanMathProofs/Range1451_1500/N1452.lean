import Mathlib.Tactic

namespace LeanMathProofs.Range1451_1500.N1452
/-! UKMT Junior Mathematical Olympiad 2024 B4. Piggy bank with x pound coins and y pennies, at least one coin; swapping counts halves the total value.
Official problem: https://ukmt.org.uk/wp-content/uploads/2024/06/JMO-2024-Questions.pdf#page=3 -/
theorem classify (x y : ℤ) (hx : 0≤x) (hy : 0≤y) (hpos : 0<x+y) :
    100*x+y=2*(100*y+x) ↔
      ∃ k : ℤ, 0<k ∧ x=199*k ∧ y=98*k := by
  constructor
  · intro h
    let k := 33*x-67*y
    have hu : x=199*k := by dsimp [k]; linarith
    have hv : y=98*k := by linarith
    exact ⟨k,by linarith,hu,hv⟩
  · rintro ⟨k,hk,rfl,rfl⟩; ring
theorem minimum (x y : ℤ) (hx : 0≤x) (hy : 0≤y) (hpos : 0<x+y)
    (h : 100*x+y=2*(100*y+x)) : 19998≤100*x+y := by
  obtain ⟨k,hk,rfl,rfl⟩ := (classify x y hx hy hpos).1 h
  omega
theorem attained : (100:ℤ)*199+98=19998 ∧ 100*199+98=2*(100*98+199) := by decide
#print axioms classify
#print axioms minimum
#print axioms attained
end LeanMathProofs.Range1451_1500.N1452

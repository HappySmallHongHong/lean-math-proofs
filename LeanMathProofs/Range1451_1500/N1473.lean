import Mathlib

namespace LeanMathProofs.Range1451_1500.N1473

-- Line through the endpoints expressed by the two-point determinant.
theorem secant_line (x y : ℝ) :
    (x+8)*(-14)=(y-6)*2 ↔ y= -7*x-50 := by constructor <;> intro h <;> linarith
-- A point belongs to the perpendicular bisector iff its squared distances coincide.
theorem perpendicular_bisector (x y : ℝ) :
    (x+8)^2+(y-6)^2=(x+6)^2+(y+8)^2 ↔ x=7*y := by
  constructor <;> intro h <;> nlinarith
theorem circle_intersection (x y : ℝ)
    (hline : x=7*y) :
    x^2+y^2=100 ↔ (x=7*Real.sqrt 2 ∧ y=Real.sqrt 2) ∨
       (x= -(7*Real.sqrt 2) ∧ y= -(Real.sqrt 2)) := by
  have hs : (Real.sqrt 2)^2=2 := Real.sq_sqrt (by norm_num)
  constructor
  · intro h
    rw [hline] at h
    have h0 : (y-Real.sqrt 2)*(y+Real.sqrt 2)=0 := by nlinarith
    rcases mul_eq_zero.mp h0 with h1|h1
    · left; constructor <;> linarith
    · right; constructor <;> linarith
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> nlinarith
theorem diameter_length :
   Real.sqrt ((7*Real.sqrt 2- -(7*Real.sqrt 2))^2+
     (Real.sqrt 2- -(Real.sqrt 2))^2)=20 := by
  have hs : (Real.sqrt 2)^2=2 := Real.sq_sqrt (by norm_num)
  rw [show (7*Real.sqrt 2- -(7*Real.sqrt 2))^2+
     (Real.sqrt 2- -(Real.sqrt 2))^2=400 by nlinarith]
  norm_num

#print axioms secant_line
#print axioms perpendicular_bisector
#print axioms circle_intersection
#print axioms diameter_length

end LeanMathProofs.Range1451_1500.N1473

import Mathlib

namespace LeanMathProofs.Range1551_1600.N1589

def score (p q r x y z : ℤ) : ℕ :=
  (if p=x then 1 else 0)+(if q=y then 1 else 0)+(if r=z then 1 else 0)

theorem unique_quiz (x y z : ℤ)
    (a : score x y z 15 36 24 = 2)
    (b : score x y z 20 38 24 = 2)
    (c : score x y z 15 54 24 = 2) :
    x=15 ∧ y=38 ∧ z=24 ∧ x+y+z=77 := by
  unfold score at *
  split_ifs at * <;> omega

theorem witness : score 15 38 24 15 36 24=2 ∧
    score 15 38 24 20 38 24=2 ∧ score 15 38 24 15 54 24=2 := by decide

#print axioms unique_quiz
#print axioms witness

end LeanMathProofs.Range1551_1600.N1589

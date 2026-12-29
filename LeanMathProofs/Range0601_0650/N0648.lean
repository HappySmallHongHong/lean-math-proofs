import Mathlib.Tactic

namespace LeanMathProofs.Range0601_0650.N0648

/-- Simultaneous exchange of one quarter of each inventory. -/
def step (p : ℚ×ℚ) : ℚ×ℚ := (3*p.1/4+p.2/4,3*p.2/4+p.1/4)

theorem difference_halves (p : ℚ×ℚ) : (step p).1-(step p).2=(p.1-p.2)/2 := by
  simp [step]; ring

theorem after_three (a b : ℚ) (h : a-b=16) :
    (step (step (step (a,b)))).1-(step (step (step (a,b)))).2=2 := by
  rw [difference_halves,difference_halves,difference_halves]
  norm_num [h]

#print axioms difference_halves
#print axioms after_three
end LeanMathProofs.Range0601_0650.N0648

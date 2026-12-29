import Mathlib.Tactic.IntervalCases
/-! Source: https://cemc.uwaterloo.ca/sites/default/files/documents/2023/2023FermatContest.html
Q18. Each four-jump cycle shifts (-2,-2) cm. The displacement for
the remaining 0,1,2,3 jumps is respectively (0,0),(1,0),(1,2),(-2,2).
Classify the number of jumps ending at the specified position. -/
namespace LeanMathProofs.Range0451_0500.N0470
def dx (n : ℕ) : ℤ := -2*((n/4 : ℕ):ℤ) + if n%4=0 then 0 else if n%4=3 then -2 else 1
def dy (n : ℕ) : ℤ := -2*((n/4 : ℕ):ℤ) + if n%4<2 then 0 else 2
theorem step_x (n : ℕ) :
    dx (n+1)=dx n+(if n%4=0 then 1 else if n%4=2 then -3 else 0) := by
  unfold dx
  split_ifs <;> omega
theorem step_y (n : ℕ) :
    dy (n+1)=dy n+(if n%4=1 then 2 else if n%4=3 then -4 else 0) := by
  unfold dy
  split_ifs <;> omega
theorem start : dx 0=0 ∧ dy 0=0 := by decide
theorem position_iff (n : ℕ) : dx n = -162 ∧ dy n = -158 ↔ n=323 := by
  unfold dx dy
  split_ifs <;> omega
theorem digit_square_sum : (323/100)^2 + (323/10%10)^2 + (323%10)^2 = (22:ℕ) := by decide
#print axioms step_x
#print axioms step_y
#print axioms start
#print axioms position_iff
#print axioms digit_square_sum
end LeanMathProofs.Range0451_0500.N0470

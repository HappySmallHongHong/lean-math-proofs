import Mathlib

set_option maxHeartbeats 20000000
set_option maxRecDepth 100000
/-! HMMT Feb 2025 Guts Q26.
    Primary: https://hmmt-archive.s3.amazonaws.com/tournaments/2025/feb/guts/problems.pdf#page=4
    Official solution: https://hmmt-archive.s3.amazonaws.com/tournaments/2025/feb/guts/solutions.pdf#page=13
    Original mathematical formalization. -/
namespace LeanMathProofs.Range1751_1800.N1774
open BigOperators

theorem step (x z : ℚ) (hz:z≠0) : (x/z)*x+((z-x)/z)*(x+1)=x+(z-x)/z := by field_simp; ring
def expect : ℕ→ℚ | 0=>20 | n+1=>expect n+((45+n)-expect n)/(45+n)
theorem closed (n:ℕ) : expect n=(45+n-(220:ℚ)/(44+n))/2 := by
  induction n with
  | zero => norm_num [expect]
  | succ n ih => rw [expect,ih]; push_cast; field_simp; ring
theorem answer : expect 44=173/4 := by rw [closed]; norm_num
#print axioms step
#print axioms closed
#print axioms answer

end LeanMathProofs.Range1751_1800.N1774

import Mathlib.Tactic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Real.Basic

set_option maxHeartbeats 20000000
set_option maxRecDepth 100000
/-! HMMT Nov 2024 Guts Q26.
    Primary: https://hmmt-archive.s3.amazonaws.com/tournaments/2024/nov/guts/problems.pdf#page=5
    Official solution: https://hmmt-archive.s3.amazonaws.com/tournaments/2024/nov/guts/solutions.pdf#page=14
    Original mathematical formalization. -/
namespace LeanMathProofs.Range1751_1800.N1784
open BigOperators

theorem stage (a b c:ℚ) : ((a+1)*(b-1)*c+(a-1)*(b+1)*c+(a+1)*b*(c-1)+(a-1)*b*(c+1)+a*(b+1)*(c-1)+a*(b-1)*(c+1))/6=a*b*c-(a+b+c)/3 := by ring
theorem invariant (a b c:ℚ) : (a+1)+(b-1)+c=a+b+c ∧ (a-1)+(b+1)+c=a+b+c ∧ (a+1)+b+(c-1)=a+b+c ∧ (a-1)+b+(c+1)=a+b+c ∧ a+(b+1)+(c-1)=a+b+c ∧ a+(b-1)+(c+1)=a+b+c := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> ring
def expect : ℕ→ℚ | 0=>20*24*25 | n+1=>expect n-23
theorem recurrence (n:ℕ) : expect n=12000-23*n := by induction n with | zero=>norm_num [expect] | succ n ih=>rw [expect,ih]; push_cast; ring
theorem answer : expect 10=11770 := by rw [recurrence]; norm_num
#print axioms stage
#print axioms invariant
#print axioms recurrence
#print axioms answer

end LeanMathProofs.Range1751_1800.N1784

import Mathlib.Tactic
/-! Andy Liu, Heaven and Earth, Mathematics Competitions 25(2) (2012),
Earthly P9 solution p20: the inferred alternating pattern is not the general
local rule; instead the local Boolean recurrence forces period 3.
The stated answer for 7 seats is unchanged. -/
namespace LeanMathProofs.Corrections.C0029
def Rule (b : ℕ→Bool) : Prop := ∀ n, b (n+1)=(b n != b (n+2))
theorem local_period (a b c d : Bool) (h1 : b=(a != c)) (h2 : c=(b != d)) :
    d=a := by
  revert h1 h2
  cases a <;> cases b <;> cases c <;> cases d <;> decide
theorem period_three (b : ℕ→Bool) (h : Rule b) (n : ℕ) : b (n+3)=b n := by
  exact local_period (b n) (b (n+1)) (b (n+2)) (b (n+3)) (h n) (h (n+1))
def Six : Fin 6 → Bool := fun n => n.val%3 != 2
theorem six_local : ∀ n : Fin 6, Six (n+1)=(Six n != Six (n+2)) := by decide +kernel
theorem six_non_alternating : Six 0=true ∧ Six 1=true ∧ Six 2=false := by decide
#print axioms local_period
#print axioms period_three
#print axioms six_local
#print axioms six_non_alternating
end LeanMathProofs.Corrections.C0029

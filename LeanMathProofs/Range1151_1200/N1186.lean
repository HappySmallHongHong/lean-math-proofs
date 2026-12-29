import Mathlib.Tactic
namespace LeanMathProofs.Range1151_1200.N1186
/- Sum positive integers at most 2006 whose decimal representation has no 7.
Leading zero padding introduces no 7, and the zero term contributes nothing. -/
def valid (n : ℕ) : Bool :=
  n % 10 != 7 && n / 10 % 10 != 7 && n / 100 % 10 != 7 && n / 1000 % 10 != 7
def total : ℕ := ((List.range 2007).filter valid).sum
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem solution : total = 1426337 := by decide
#print axioms solution
end LeanMathProofs.Range1151_1200.N1186

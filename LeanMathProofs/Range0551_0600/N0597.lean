import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
/-! Source: https://cemc.uwaterloo.ca/sites/default/files/documents/2021/2021FermatContest.html
Q23. Figure n for n≥1 has triangular rows of length 1 through 2^n;
base length doubles at each construction. Exactly three copies of
the predecessor contribute unshaded dots, and the intervening
triangular space contains only shaded dots. Thus unshaded count3^n.
Count total minus unshaded and find first figure with ≥100000 shaded. -/
namespace LeanMathProofs.Range0551_0600.N0597
def width (n : ℕ) : ℕ := 2^n
def unshaded (n : ℕ) : ℕ := 3^n
def shaded (n : ℕ) : ℕ := width n*(width n+1)/2-unshaded n
theorem width_step (n : ℕ) : width (n+1)=2*width n := by
  simp [width,pow_succ,Nat.mul_comm]
theorem unshaded_step (n : ℕ) : unshaded (n+1)=3*unshaded n := by
  simp [unshaded,pow_succ,Nat.mul_comm]
theorem start : width 1=2 ∧ unshaded 1=3 ∧ shaded 1=0 := by decide
theorem minimal : 100000≤shaded 9 ∧ (∀ n : ℕ, 1≤n → n<9 → shaded n<100000) := by
  constructor
  · decide
  · intro n h1 h2
    interval_cases n <;> decide
theorem count9 : shaded 9=111645 := by decide
#print axioms width_step
#print axioms unshaded_step
#print axioms start
#print axioms minimal
#print axioms count9
end LeanMathProofs.Range0551_0600.N0597

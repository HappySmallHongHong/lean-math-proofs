import Mathlib.Tactic
namespace LeanMathProofs.Range1301_1350.N1342
-- Zhao, Integers 25 (2025), A100, proof Theorem 1 Eq. (6), p.3.
theorem solution (A : ℕ → ℝ)
    (rec : ∀ n : ℕ, ((n:ℝ)+2)*A (n+2) =
      2*((n:ℝ)+2)*A (n+1)+3*(n:ℝ)*A n) (n : ℕ) :
  A (n+2)-2*A (n+1)+A n = 2*(2*(n:ℝ)+1)/((n:ℝ)+2)*A n := by
  have hn : (n:ℝ)+2 ≠ 0 := by positivity
  have h := rec n
  field_simp [hn]
  linarith
#print axioms solution
end LeanMathProofs.Range1301_1350.N1342

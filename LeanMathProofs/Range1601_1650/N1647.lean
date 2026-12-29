import Mathlib

/- CMS CLMC2026 C1. Quadratic interpolates 19,37,61; first sum above one million is n=99.
   Real coefficients and exact sum bridge, natural induction and threshold iff. -/

namespace LeanMathProofs.Range1601_1650.N1647
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000

theorem coeffs (a b c : ℝ) (h1 : a+b+c=19) (h2 : 4*a+2*b+c=37) (h3 : 9*a+3*b+c=61) : a=3 ∧ b=9 ∧ c=7 := by constructor; linarith; constructor <;> linarith
def S : ℕ → ℕ
| 0 => 0
| n+1 => S n + 3*(n+1)^2+9*(n+1)+7
theorem closed (n : ℕ) : S n = n^3+6*n^2+12*n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [S,ih]; ring
theorem first (n : ℕ) : S n>1000000 ↔ 99≤n := by
  rw [closed]
  constructor
  · intro h
    by_contra! hn
    have h1 : n^2≤98^2 := Nat.pow_le_pow_left (by omega) _
    have h2 : n^3≤98^3 := Nat.pow_le_pow_left (by omega) _
    omega
  · intro h
    have h1 : 99^2≤n^2 := Nat.pow_le_pow_left h _
    have h2 : 99^3≤n^3 := Nat.pow_le_pow_left h _
    omega


theorem source_sum (n : ℕ) (a b c : ℝ) (h1 : a+b+c=19)
    (h2 : 4*a+2*b+c=37) (h3 : 9*a+3*b+c=61) :
    (∑ k ∈ Finset.range n, (a*(k+1)^2+b*(k+1)+c)) = (S n:ℝ) := by
  rcases coeffs a b c h1 h2 h3 with ⟨rfl,rfl,rfl⟩
  induction n with
  | zero => simp [S]
  | succ n ih =>
    rw [Finset.sum_range_succ,ih,S]
    push_cast
    ring

#print axioms source_sum
#print axioms coeffs
#print axioms closed
#print axioms first
end LeanMathProofs.Range1601_1650.N1647

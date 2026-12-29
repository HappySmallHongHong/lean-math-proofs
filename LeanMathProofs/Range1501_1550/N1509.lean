import Mathlib
namespace LeanMathProofs.Range1501_1550.N1509
-- Pain Theorem 5: closed-form solution of published determinant recurrence
-- (Theorem 2). We prove both parameter branches, not the determinant expansion.
theorem recurrence_closed_form (x y : ℝ) (D : ℕ → ℝ) (h1 : D 1=y)
    (hrec : ∀ n : ℕ, 1≤n → D (n+1)=(y-1)*D n+(y-x)^n) :
    ∀ n : ℕ, 1≤n → x ≠ 1 →
      D n = (x*(y-1)^n-(y-x)^n)/(x-1) := by
  intro n hn hx
  have hden : x-1 ≠ 0 := sub_ne_zero.mpr hx
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hn0 : n=0
    · subst n
      rw [h1]
      norm_num
      field_simp
      ring
    · rw [hrec n (by omega),ih (by omega),pow_succ,pow_succ]
      field_simp
      ring
theorem recurrence_x_one (y : ℝ) (D : ℕ → ℝ) (h1 : D 1=y)
    (hrec : ∀ n : ℕ, 1≤n → D (n+1)=(y-1)*D n+(y-1)^n) :
    ∀ n : ℕ, 1≤n → D n = (y-1)^(n-1)*(y+n-1) := by
  intro n hn
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hn0 : n=0
    · subst n
      simp [h1]
    · have hn1 : 1≤n := by omega
      rw [hrec n hn1,ih hn1]
      have hpow : (y-1)^n = (y-1)^(n-1)*(y-1) := by
        conv_lhs => rw [show n=n-1+1 by omega,pow_succ]
      simp only [Nat.add_sub_cancel]
      rw [hpow]
      push_cast
      ring
#print axioms recurrence_closed_form
#print axioms recurrence_x_one
end LeanMathProofs.Range1501_1550.N1509

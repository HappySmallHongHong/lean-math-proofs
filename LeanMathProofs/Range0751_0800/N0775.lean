import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
/-! CEMC 2023 Galois Q3(d).
Triangle bounded by x-axis, y=4x, x=a has area 2*a².
a₀=1. Each successive positive abscissa halves the previous triangle area.
-/
namespace LeanMathProofs.Range0751_0800.N0775
theorem squared (a : ℕ → ℝ) (N : ℕ) (ha0 : a 0=1)
    (hhalf : ∀ n < N, 2*(2*(a (n+1))^2)=2*(a n)^2) :
    ∀ n ≤ N, (a n)^2*(2:ℝ)^n=1 := by
  intro n
  induction n with
  | zero => intro _; norm_num [ha0]
  | succ n ih =>
    intro hle
    have hn : n < N := by omega
    have h := hhalf n hn
    have h1 : 2*(a (n+1))^2=(a n)^2 := by linarith
    calc
      (a (n+1))^2*(2:ℝ)^(n+1) = (2*(a (n+1))^2)*2^n := by rw [pow_succ]; ring
      _ = 1 := by rw [h1,ih (by omega)]

theorem answer (a : ℕ → ℝ) (ha0 : a 0=1) (hpos : 0<a 12)
    (hhalf : ∀ n < 12, 2*(2*(a (n+1))^2)=2*(a n)^2) : a 12=1/64 := by
  have h := squared a 12 ha0 hhalf 12 (by decide)
  norm_num at h
  have hfactor : (a 12-1/64)*(a 12+1/64)=0 := by nlinarith
  rcases mul_eq_zero.mp hfactor with he|he <;> linarith
#print axioms squared
#print axioms answer
end LeanMathProofs.Range0751_0800.N0775

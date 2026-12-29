import Mathlib
open scoped BigOperators
open Finset
namespace LeanMathProofs.Range1401_1450.N1419
def f (a b : ℂ) : ℕ → ℂ
  | 0 => 0
  | 1 => 1
  | n+2 => a*f a b (n+1)+b*f a b n
def l (a b : ℂ) : ℕ → ℂ
  | 0 => 2
  | 1 => a
  | n+2 => a*l a b (n+1)+b*l a b n
theorem lucas_next (a b : ℂ) (n : ℕ) :
    l a b (n+1) = f a b (n+2) + b*f a b n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [l,f]
  | one => simp [l,f]; ring
  | more n h0 h1 =>
    rw [show n+2+1 = (n+1)+2 by omega, l, h1, h0]
    simp only [f]
    ring
#print axioms lucas_next
noncomputable def wsum (w : ℂ) (g : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ i ∈ Finset.range (n+1), w^(n-i)*g i
theorem wsum_step (w : ℂ) (g : ℕ → ℂ) (n : ℕ) :
    wsum w g (n+1) = w*wsum w g n + g (n+1) := by
  unfold wsum
  rw [Finset.sum_range_succ, Finset.mul_sum]
  simp only [tsub_self, pow_zero, one_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  rw [show n+1-i = n-i+1 by omega, pow_succ]
  ring
#print axioms wsum_step
theorem weighted_fibonacci_even_odd (a b : ℂ) (_hd : a^2+4*b ≠ 0) (n : ℕ) :
    (a^2+4*b)*wsum (-b) (fun i => f a b (2*i)) n = l a b (2*n+1)-a*(-b)^n ∧
    (a^2+4*b)*wsum (-b) (fun i => f a b (2*i+1)) n = l a b (2*n+2)+2*b*(-b)^n := by
  have key (k : ℕ) : (a^2+4*b)*f a b (k+1) = l a b (k+2)+b*l a b k := by
    cases k with
    | zero => simp [f,l]; ring
    | succ k =>
      rw [lucas_next, lucas_next]
      change (a^2+4*b)*f a b (k+2) = f a b (k+4)+b*f a b (k+2)+b*(f a b (k+2)+b*f a b k)
      simp only [f]; ring
  induction n with
  | zero => simp [wsum,f,l]; ring
  | succ n ih =>
    constructor
    · rw [wsum_step]
      have hk := key (2*n+1)
      rw [show 2*(n+1) = 2*n+1+1 by omega,pow_succ]
      simp only [Nat.add_assoc] at hk ⊢
      linear_combination (-b)*ih.1 + hk
    · rw [wsum_step]
      have hk := key (2*n+2)
      rw [show 2*(n+1)+1 = 2*n+2+1 by omega, show 2*(n+1)+2 = 2*n+2+2 by omega,pow_succ]
      simp only [Nat.add_assoc] at hk ⊢
      linear_combination (-b)*ih.2 + hk
#print axioms weighted_fibonacci_even_odd
end LeanMathProofs.Range1401_1450.N1419

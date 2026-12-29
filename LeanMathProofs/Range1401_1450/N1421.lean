import Mathlib
open scoped BigOperators
open Finset
namespace LeanMathProofs.Range1401_1450.N1421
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
theorem weighted_lucas_even_odd (a b : ℂ) (_hb : b ≠ 0) (n : ℕ) :
    wsum (-b) (fun i => l a b (2*i+1)) n = f a b (2*n+2) ∧
    wsum (-b) (fun i => l a b (2*i)) n = f a b (2*n+1)+(-b)^n := by
  induction n with
  | zero => simp [wsum,f,l]; ring
  | succ n ih =>
    constructor
    · rw [wsum_step, ih.1]
      rw [show 2*(n+1)+1 = (2*n+2)+1 by omega, lucas_next]
      rw [show 2*(n+1)+2 = (2*n+2)+2 by omega]
      ring
    · rw [wsum_step, ih.2]
      rw [show 2*(n+1) = (2*n+1)+1 by omega, lucas_next]
      rw [pow_succ]
      simp only [Nat.add_assoc]
      ring
#print axioms weighted_lucas_even_odd
end LeanMathProofs.Range1401_1450.N1421

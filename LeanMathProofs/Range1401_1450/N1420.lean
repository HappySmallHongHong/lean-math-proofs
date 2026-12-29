import Mathlib
open scoped BigOperators
open Finset
namespace LeanMathProofs.Range1401_1450.N1420
def f (a b : ℂ) : ℕ → ℂ
  | 0 => 0
  | 1 => 1
  | n+2 => a*f a b (n+1)+b*f a b n
def l (a b : ℂ) : ℕ → ℂ
  | 0 => 2
  | 1 => a
  | n+2 => a*l a b (n+1)+b*l a b n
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
theorem geometric_fibonacci_convolution (a b c : ℂ) (_hc : c ≠ 0)
    (hd : c^2-a*c-b ≠ 0) (n : ℕ) (hn : 0 < n) :
    wsum c (fun i => f a b (i+1)) (n-1) =
      (c^(n+1)-c*f a b (n+1)-b*f a b n)/(c^2-a*c-b) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  simp only [Nat.succ_sub_one]
  apply (eq_div_iff hd).2
  clear hn
  induction k with
  | zero => simp [wsum,f]; ring
  | succ k ih =>
    rw [wsum_step]
    simp only [Nat.succ_eq_add_one] at *
    have hf : f a b (k+1+1+1) = a*f a b (k+1+1)+b*f a b (k+1) := rfl
    rw [pow_succ, hf]
    linear_combination c*ih
#print axioms geometric_fibonacci_convolution
end LeanMathProofs.Range1401_1450.N1420

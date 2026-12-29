import Mathlib
namespace LeanMathProofs.Range1401_1450.N1417
open Finset
def f (a b : ℂ) : ℕ → ℂ
  | 0 => 0
  | 1 => 1
  | n+2 => a*f a b (n+1)+b*f a b n
theorem addition_formula (a b : ℂ) (n k : ℕ) :
    f a b (n+k+1) = f a b (n+1)*f a b (k+1)+b*f a b n*f a b k := by
  induction k using Nat.twoStepInduction with
  | zero => simp [f]
  | one => simp [f]; ring
  | more k h0 h1 =>
    rw [show n+(k+2)+1=(n+k+1)+2 by omega, f]
    rw [show n+k+1+1=n+(k+1)+1 by omega,h1,h0]
    simp only [f]
    ring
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
theorem weighted_fibonacci_product (a b : ℂ) (n : ℕ) :
    wsum (-b) (fun i => f a b (2*i)) n = f a b n*f a b (n+1) := by
  induction n with
  | zero => simp [wsum,f]
  | succ n ih =>
    rw [wsum_step, ih]
    have ha := addition_formula a b (n+1) n
    rw [show 2*(n+1)=n+1+n+1 by omega,ha]
    ring
#print axioms addition_formula
#print axioms wsum_step
#print axioms weighted_fibonacci_product
end LeanMathProofs.Range1401_1450.N1417

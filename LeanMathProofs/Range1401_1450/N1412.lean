import Mathlib
open Finset
namespace LeanMathProofs.Range1401_1450.N1412
def u (s t : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | n+2 => s*u s t (n+1)+t*u s t n
noncomputable def tri (s t : ℝ) (n : ℕ) := u s t n * u s t (n+1) / s
noncomputable def wsum (w : ℝ) (g : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, w^(n-(i+1))*g i
theorem wsum_step (w : ℝ) (g : ℕ → ℝ) (n : ℕ) :
    wsum w g (n+1) = w*wsum w g n + g n := by
  unfold wsum
  rw [Finset.sum_range_succ, Finset.mul_sum]
  simp only [tsub_self, pow_zero, one_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  rw [show n+1-(i+1) = n-(i+1)+1 by omega,pow_succ]
  ring
theorem lucas_triangular_cubes (s t : ℝ) (hs : s ≠ 0) (_ht : t ≠ 0) (n : ℕ) :
    wsum (t^2) (fun i => (u s t (i+2)+t*u s t i)/s*(u s t (i+1))^3) n =
      (tri s t n)^2 := by
  induction n with
  | zero => simp [wsum,tri,u]
  | succ n ih =>
    rw [wsum_step,ih]
    unfold tri
    have hrec : u s t (n+2) = s*u s t (n+1)+t*u s t n := rfl
    rw [show n+1+1=n+2 by omega,hrec]
    field_simp
    ring
#print axioms wsum_step
#print axioms lucas_triangular_cubes
end LeanMathProofs.Range1401_1450.N1412

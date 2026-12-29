import Mathlib.Tactic
/-!
Crux Mathematicorum 47(3), March 2021, solution of MA86, pp123–124.
Page124 prints z_n=x_{n+4}+y_{n+4}, but the computation and listed values
use the difference. Here x,y denote the source sequences shifted by4.
Only the stated recurrence's algebra is checked, NOT the geometric
path counting recursion or a new counted theorem.
-/
namespace LeanMathProofs.Corrections.C0017

def Coupled (x y : ℕ → ℤ) : Prop :=
  ∀ n, x (n+2)=x (n+1)+y n ∧ y (n+2)=y (n+1)+x n

theorem difference_rec (x y : ℕ → ℤ) (h : Coupled x y) (n : ℕ) :
    x (n+2)-y (n+2)=(x (n+1)-y (n+1))-(x n-y n) := by
  obtain ⟨hx,hy⟩ := h n
  linarith

theorem printed_sum_zero_false (x y : ℕ→ℤ) (hx : x 0=4) (hy : y 0=4) :
    x 0+y 0≠0 ∧ x 0-y 0=0 := by omega

theorem printed_rec_false (x y : ℕ→ℤ) (h : Coupled x y)
    (hx : x 0=4) (hy : y 0=4) (hx1 : x 1=6) (hy1 : y 1=7) :
    x 2+y 2≠(x 1+y 1)-(x 0+y 0) := by
  obtain ⟨h1,h2⟩ := h 0
  norm_num at h1 h2
  omega

theorem period_six (z : ℕ→ℤ) (h : ∀ n, z (n+2)=z (n+1)-z n) (n : ℕ) :
    z (n+6)=z n := by
  have hneg (k : ℕ) : z (k+3)= -z k := by
    have h1 := h k
    have h2 := h (k+1)
    rw [show k+1+2=k+3 by omega, show k+1+1=k+2 by omega] at h2
    omega
  have h1 := hneg n
  have h2 := hneg (n+3)
  rw [show n+3+3=n+6 by omega] at h2
  omega

theorem shifted_equality (x y : ℕ→ℤ) (h : Coupled x y) (h0 : x 0=y 0) (k : ℕ) :
    x (6*k)=y (6*k) := by
  let z := fun n => x n-y n
  have hz : ∀ n, z (n+2)=z (n+1)-z n := difference_rec x y h
  have hper := period_six z hz
  have h0' : z 0=0 := by simp [z,h0]
  have hzero (m : ℕ) : z (6*m)=0 := by
    induction m with
    | zero => simpa using h0'
    | succ m ih => rw [show 6*(m+1)=6*m+6 by omega,hper,ih]
  exact sub_eq_zero.mp (hzero k)

theorem source_target (x y : ℕ→ℤ) (h : Coupled x y) (h0 : x 0=y 0) :
    x 2010=y 2010 := by exact shifted_equality x y h h0 335

#print axioms difference_rec
#print axioms printed_sum_zero_false
#print axioms printed_rec_false
#print axioms period_six
#print axioms shifted_equality
#print axioms source_target
end LeanMathProofs.Corrections.C0017

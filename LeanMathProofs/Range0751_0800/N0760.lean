import Mathlib.Data.Real.Basic
import Mathlib.Tactic
namespace LeanMathProofs.Range0751_0800.N0760
lemma period (f : ℝ→ℝ) (h : ∀ x, f x=f (x-1)+f (x+1)) (x : ℝ) :
    f (x+6)=f x := by
  have h1 := h (x+1)
  have h2 := h (x+2)
  have h3 := h (x+3)
  have h4 := h (x+4)
  have h5 := h (x+5)
  rw [show x+1-1=x by ring,show x+1+1=x+2 by ring] at h1
  rw [show x+2-1=x+1 by ring,show x+2+1=x+3 by ring] at h2
  rw [show x+3-1=x+2 by ring,show x+3+1=x+4 by ring] at h3
  rw [show x+4-1=x+3 by ring,show x+4+1=x+5 by ring] at h4
  rw [show x+5-1=x+4 by ring,show x+5+1=x+6 by ring] at h5
  linarith
lemma repeats (f : ℝ→ℝ) (h : ∀ x, f x=f (x-1)+f (x+1)) (x:ℝ) (n:ℕ) :
    f (x+6*n)=f x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ,show x+6*((n:ℝ)+1)=(x+6*n)+6 by ring,period f h,ih]
theorem solution (f : ℝ→ℝ) (h : ∀ x, f x=f (x-1)+f (x+1)) (h1 : f 1=1) (_h2 : f 2=3) :
    f 2008= -1 := by
  have h3 := h 2
  have h4 := h 3
  norm_num at h3 h4
  have hh := repeats f h 4 334
  norm_num at hh
  linarith
#print axioms solution
end LeanMathProofs.Range0751_0800.N0760

import Mathlib.Tactic
namespace Batch24.ArithmeticProgressionPolynomial
-- Kakuma, INTEGERS 26 (2026), A92, Lemma 1. Recursive Horner form of A_m.
def A (a d x : ℂ) : ℕ→ℂ
  | 0=>a
  | m+1=>x*A a d x m+(a+(m+1:ℕ)*d)
theorem identity (a d x : ℂ) (m : ℕ) :
    A a d x m*(x-1)^2=a*x^(m+2)-(a-d)*x^(m+1)-
      (a+((m:ℂ)+1)*d)*x+(a+(m:ℂ)*d) := by
  induction m with
  | zero => simp [A];ring
  | succ m ih =>
    rw [A,add_mul,mul_assoc,ih]
    push_cast
    simp only [show m+1+2=m+2+1 by omega,pow_succ x (m+2)]
    ring
theorem solution (a d z : ℂ) (m : ℕ) (h : A a d z m=0 ∨ z=1)
    (hn : a*z-(a-d)≠0) :
    z^(m+1)=((a+((m:ℂ)+1)*d)*z-(a+(m:ℂ)*d))/(a*z-(a-d)) := by
  have H:=identity a d z m
  have H0 : A a d z m*(z-1)^2=0 := by
    rcases h with h|rfl
    · simp [h]
    · simp
  rw [H0,pow_succ z (m+1)] at H
  apply (eq_div_iff hn).2
  linear_combination -H
#print axioms identity
#print axioms solution
end Batch24.ArithmeticProgressionPolynomial

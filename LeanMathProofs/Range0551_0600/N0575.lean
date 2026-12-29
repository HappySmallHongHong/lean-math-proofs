import Mathlib.Data.Nat.Digits
import Mathlib.Tactic
namespace LeanMathProofs.Range0551_0600.N0575
/-- Number formed by n copies of digit 3. -/
def r : ℕ → ℕ
| 0 => 0
| n+1 => 3+10*r n
lemma rep (n : ℕ) : 3*r n+1=10^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [r,pow_succ,←ih]
    ring
lemma sum_digits (n : ℕ) : (Nat.digits 10 (r n)).sum=3*n := by
  induction n with
  | zero => simp [r]
  | succ n ih =>
    rw [r,Nat.digits_add 10 (by decide) 3 (r n) (by decide) (Or.inl (by decide)), List.sum_cons,ih]
    omega
lemma quotient (n : ℕ) : (10^(2*n)-1)/(3*(10^n+1))=r n := by
  have he : 10^(2*n)=3*(10^n+1)*r n+1 := by
    rw [Nat.mul_comm 2 n, pow_mul, ← rep n]
    ring
  have h : 10^(2*n)-1 = r n*(3*(10^n+1)) := by
    rw [he, Nat.add_sub_cancel]
    ring
  rw [h,Nat.mul_div_cancel]
  positivity
theorem solution (n : ℕ) (_hn : 0<n) :
    (Nat.digits 10 ((10^(2*n)-1)/(3*(10^n+1)))).sum=567 ↔ n=189 := by
  rw [quotient,sum_digits]
  omega
#print axioms solution
end LeanMathProofs.Range0551_0600.N0575

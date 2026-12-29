import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
open scoped BigOperators
namespace LeanMathProofs.Range0201_0250.N0226
def F (n : ℕ) : ℕ := ∏ k ∈ Finset.range n, (k+1).factorial
private theorem step (n : ℕ) : F (n+1) = F n * (n+1).factorial := by
  simp [F, Finset.prod_range_succ]
theorem factorization (n : ℕ) :
    ∃ M : ℕ, 0<M ∧ F (4*n)=M^2*(2*n).factorial := by
  induction n with
  | zero => exact ⟨1, by decide, by simp [F]⟩
  | succ n ih =>
    obtain ⟨m, hm, he⟩ := ih
    refine ⟨m*2*(4*n+1).factorial*(4*n+3).factorial, by positivity, ?_⟩
    rw [show 4*(n+1)=4*n+1+1+1+1 by omega, step, step, step, step, he]
    rw [show (2*(n+1))=2*n+1+1 by omega]
    rw [Nat.factorial_succ (2*n+1), Nat.factorial_succ (2*n)]
    rw [Nat.factorial_succ (4*n+1), Nat.factorial_succ (4*n+1+1+1)]
    ring_nf
theorem example12 : ∃ M : ℕ, 0<M ∧ F 12=M^2*Nat.factorial 6 := by
  simpa using factorization 3
end LeanMathProofs.Range0201_0250.N0226
#print axioms LeanMathProofs.Range0201_0250.N0226.factorization
#print axioms LeanMathProofs.Range0201_0250.N0226.example12

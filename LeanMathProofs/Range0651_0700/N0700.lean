import Mathlib.Tactic
namespace LeanMathProofs.Range0651_0700.N0700
theorem unbounded (B : ℕ) : ∃ n x y z : ℕ,
    B<n ∧ n=x^2+y^2 ∧ n=z^2+3 := by
  let k := B+1
  have hk : 1≤k := by dsimp [k]; omega
  have h : 2 ≤ 2*k^2 := by nlinarith
  have h1 : 2*k^2-2+2=2*k^2 := by omega
  have h2 : 2*k^2-1+1=2*k^2 := by omega
  refine ⟨(2*k)^2+(2*k^2-2)^2,2*k,2*k^2-2,2*k^2-1,?_,rfl,?_⟩
  · dsimp [k]; nlinarith [sq_nonneg (2*k^2-2 : ℤ)]
  · zify at h1 h2 ⊢
    push_cast at *
    nlinarith
#print axioms unbounded
end LeanMathProofs.Range0651_0700.N0700

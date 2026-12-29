import Mathlib.Tactic
namespace LeanMathProofs.Range1351_1400.N1390
open scoped BigOperators
-- Kim and Stolarsky, INTEGERS 26 (2026) A98, Theorem 1 equation (7).
noncomputable def T (n : ℕ) : ℝ := (n:ℝ)*((n:ℝ)+1)/2
noncomputable def L (m : ℕ) (x : ℝ) := (∑ j∈Finset.range (m+1),(2*(j:ℝ)+1)^3)+x^3+
    ∑ j∈Finset.range m,((2+x)*((j:ℝ)+1))^3
noncomputable def R (m : ℕ) (x : ℝ) := (T (2*m+1)+(1+T m)*x)^2
noncomputable def Q (m : ℕ) (x : ℝ) := ∑ j∈Finset.range (m+1),
   (4*(j:ℝ)+1+(j:ℝ)*x)*(((j:ℝ)+1)*((j:ℝ)-2)+(j:ℝ)^2*x)
theorem solution (m : ℕ) (x : ℝ) : L m x-R m x=x*Q m x-x^2+x^3 := by
  induction m with
  | zero => norm_num [L,R,Q,T];ring
  | succ m ih =>
    unfold L R Q T at ih ⊢
    rw [Finset.sum_range_succ (fun j : ℕ=>(2*(j:ℝ)+1)^3) (m+1),Finset.sum_range_succ (fun j : ℕ=>((2+x)*((j:ℝ)+1))^3) m,Finset.sum_range_succ (fun j : ℕ=>(4*(j:ℝ)+1+(j:ℝ)*x)*(((j:ℝ)+1)*((j:ℝ)-2)+(j:ℝ)^2*x)) (m+1)]
    push_cast at ih ⊢
    linear_combination ih
#print axioms solution
end LeanMathProofs.Range1351_1400.N1390

import Mathlib

open scoped BigOperators
namespace LeanMathProofs.Range1551_1600.N1561

-- Ji–Wang–Guo, DML 18 (2026), Lemma 2.9; repeated eigenvector under cyclic-copy row aggregation.
theorem liftedEigenvector {V K : Type*} [Fintype V] [Fintype K]
    (A : V→V→ℝ) (B : (K×V)→(K×V)→ℝ) (x : V→ℝ) (lam : ℝ)
    (h : ∀ u, ∑ v,A u v*x v=lam*x u)
    (hagg : ∀ k u v, ∑ l,B (k,u) (l,v)=A u v) :
    ∀ w : K×V, ∑ z,B w z*x z.2=lam*x w.2 := by
  rintro ⟨k,u⟩
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  calc
    _ = ∑ v,(∑ l,B (k,u) (l,v))*x v := by simp_rw [Finset.sum_mul]
    _ = ∑ v,A u v*x v := by simp_rw [hagg]
    _ = _ := h u

#print axioms liftedEigenvector

end LeanMathProofs.Range1551_1600.N1561

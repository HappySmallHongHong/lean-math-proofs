import Mathlib.Tactic
namespace LeanMathProofs.Range1251_1300.N1283
open scoped BigOperators
-- Abbad & Belbachir, Integers 25 (2025), A38, Corollary 2, p.11.
-- Use U : ℤ → ℝ extended by zero at nonpositive indices. Its positive recurrence starts
-- at n=1, encoding the source's initial powers x^(n−1) before the longer recurrence.
theorem solution (r : ℕ) (x y : ℝ) (U : ℤ → ℝ) (hz : ∀ k ≤ 0,U k=0)
    (h1 : U 1=1) (hrec : ∀ k : ℤ, 1≤k → U (k+1)=x*U k+y*U (k-(r:ℤ)))
    (hxy : 1-x-y≠0) (n : ℕ) :
    (∑ i∈Finset.range n,U ((i:ℤ)+1)) =
      (1-U ((n:ℤ)+1)-y*(∑ i∈Finset.range r,U ((n:ℤ)-(r:ℤ)+(i:ℤ)+1)))/(1-x-y) := by
  apply (eq_div_iff hxy).2
  induction n with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, Nat.cast_zero, zero_add, h1, zero_mul, sub_self, zero_sub]
    have hsum : (∑ i∈Finset.range r,U (0-(r:ℤ)+(i:ℤ)+1))=0 := by
      apply Finset.sum_eq_zero
      intro i hi
      have h := Finset.mem_range.mp hi
      apply hz
      exact_mod_cast (show (0:ℤ)-(r:ℤ)+(i:ℤ)+1≤0 by omega)
    simpa using congrArg (fun t : ℝ => -(y*t)) hsum.symm
  | succ n ih =>
    rw [Finset.sum_range_succ, add_mul, ih]
    push_cast
    have Hr := hrec ((n:ℤ)+1) (by omega)
    have hsumshift :
        (∑ i∈Finset.range r,U ((n:ℤ)-(r:ℤ)+(i:ℤ)+1)) + U ((n:ℤ)+1) =
        (∑ i∈Finset.range r,U ((n:ℤ)+1-(r:ℤ)+(i:ℤ)+1)) + U ((n:ℤ)+1-(r:ℤ)) := by
      let f (i : ℕ) := U ((n:ℤ)-(r:ℤ)+(i:ℤ)+1)
      have H := (Finset.sum_range_succ f r).symm.trans (Finset.sum_range_succ' f r)
      convert H using 1 <;> simp [f]; try ring
    have Hr' : U ((n:ℤ)+1+1)=x*U ((n:ℤ)+1)+y*U ((n:ℤ)+1-(r:ℤ)) := Hr
    rw [Hr']
    linear_combination (norm := ring) -y*hsumshift
#print axioms solution
end LeanMathProofs.Range1251_1300.N1283

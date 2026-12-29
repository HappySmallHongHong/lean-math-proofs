import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic
open scoped BigOperators
namespace LeanMathProofs.Range0801_0850.N0822
def triangle (n : ℕ) : ℕ := ∑ i ∈ Finset.range n, (i+1)

theorem triangle_twice (n : ℕ) : 2*triangle n=n*(n+1) := by
  induction n with
  | zero => simp [triangle]
  | succ n ih =>
    unfold triangle at *
    rw [Finset.sum_range_succ]
    nlinarith

theorem solution (n m : ℕ) (h : m+1<n) (he : triangle n=triangle m+2012) :
    n=255 ∧ m=247 := by
  let d := n-m
  have hd : n=m+d := by omega
  have heq : d*(n+m+1)=4024 := by
    have hi : n*(n+1)=m*(m+1)+d*(n+m+1) := by rw [hd]; ring
    nlinarith [triangle_twice n, triangle_twice m]
  have hd2 : 2≤d := by omega
  have hlt : d≤63 := by
    have hsmall : d≤n+m+1 := by omega
    have hsq : d*d≤4024 := by
      rw [← heq]
      exact Nat.mul_le_mul_left _ hsmall
    nlinarith
  have hdiv : d∣4024 := ⟨n+m+1,heq.symm⟩
  have hcases : d=2 ∨ d=4 ∨ d=8 := by
    have hfin : ∀ x : Fin 64, 2≤x.val → x.val∣4024 → x.val=2 ∨ x.val=4 ∨ x.val=8 := by decide +kernel
    exact hfin ⟨d,by omega⟩ hd2 hdiv
  rcases hcases with h2|h4|h8
  · rw [h2] at heq; omega
  · rw [h4] at heq; omega
  · rw [h8] at heq; omega

theorem attainable : 247+1<255 ∧ triangle 255=triangle 247+2012 := by
  have h1 := triangle_twice 255
  have h2 := triangle_twice 247
  norm_num at h1 h2 ⊢
  omega
#print axioms triangle_twice
#print axioms solution
#print axioms attainable
end LeanMathProofs.Range0801_0850.N0822

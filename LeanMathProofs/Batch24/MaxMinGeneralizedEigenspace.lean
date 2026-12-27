import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.ToLin
namespace Batch24.MaxMinGeneralizedEigenspace
open scoped BigOperators
-- JIS 28 (2025), Article 25.7.1, Theorem 1 proof, exact kernel of MAX+MIN.
theorem solution {ι : Type*} [Fintype ι] (s v : ι→ℝ) (i j : ι) (hij : s i≠s j) :
    (∀ k, (∑ l, max (s k) (s l)*v l)= -(∑ l,min (s k) (s l)*v l)) ↔
      (∑ l,v l)=0 ∧ (∑ l,s l*v l)=0 := by
  have H (k : ι) : (∑ l,max (s k) (s l)*v l)+(∑ l,min (s k) (s l)*v l)
    = s k*(∑ l,v l)+(∑ l,s l*v l) := by
    rw [← Finset.sum_add_distrib,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro l _
    rw [← add_mul, max_add_min]
    ring
  constructor
  · intro hh
    have hi:=H i
    have hj:=H j
    rw [hh i] at hi
    rw [hh j] at hj
    have hz : (s i-s j)*(∑ l,v l)=0 := by nlinarith
    have hsum := (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hij)
    refine ⟨hsum,?_⟩
    rw [hsum,mul_zero,zero_add] at hi
    linarith
  · rintro ⟨ha,hb⟩ k
    have hh:=H k
    rw [ha,hb,mul_zero,add_zero] at hh
    linarith
#print axioms solution
end Batch24.MaxMinGeneralizedEigenspace

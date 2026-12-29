import Mathlib.Tactic
open scoped BigOperators
namespace LeanMathProofs.Range0701_0750.N0703
theorem first_term (a d : ℚ)
    (h : ∑ i ∈ Finset.range 50, (a+(i:ℚ)*d)=200)
    (h' : ∑ i ∈ Finset.range 50, (a+((i:ℚ)+50)*d)=2700) :
    a = -41/2 := by
  have sum : ∑ i ∈ Finset.range 50, (i:ℚ)=1225 := by norm_num
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, ← Finset.sum_mul] at h
  rw [sum] at h
  simp only [add_mul, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, ← Finset.sum_mul] at h'
  rw [sum] at h'
  norm_num at h h'
  linarith
#print axioms first_term
end LeanMathProofs.Range0701_0750.N0703

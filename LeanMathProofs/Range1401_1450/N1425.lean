import Mathlib

open scoped BigOperators

noncomputable section

namespace LeanMathProofs.Range1401_1450.N1425

def step (r K x : ℝ) := r*K*x/(K+(r-1)*x)

 theorem unique_positive_equilibrium (r K x : ℝ) (hr : 1 < r) (hK : 0 < K) (hx : 0 < x) : step r K x=x ↔ x=K := by
  have hd : 0 < K+(r-1)*x := by exact add_pos_of_pos_of_nonneg hK (mul_nonneg (by linarith) (le_of_lt hx))
  unfold step
  rw [div_eq_iff (ne_of_gt hd)]
  constructor
  · intro h
    have hzero : (r-1)*x*(x-K)=0 := by nlinarith
    rcases mul_eq_zero.mp hzero with h₁ | h₁
    · rcases mul_eq_zero.mp h₁ with h₂ | h₂ <;> linarith
    · linarith
  · intro h
    subst x
    ring

 theorem reciprocal_linearization (r K x : ℝ) (hr : 1 < r) (hK : 0 < K) (hx : 0 < x) : 1/step r K x-1/K=(1/r)*(1/x-1/K) := by
  have hr0 : r≠0 := by linarith
  have hd : 0 < K+(r-1)*x := by exact add_pos_of_pos_of_nonneg hK (mul_nonneg (by linarith) (le_of_lt hx))
  unfold step
  field_simp [ne_of_gt hK, ne_of_gt hx, hr0, ne_of_gt hd]
  ring

 theorem valid_model : step 2 10 5=20/3 ∧ step 2 10 10=10 := by
  norm_num [step]

#print axioms unique_positive_equilibrium
#print axioms reciprocal_linearization
#print axioms valid_model

end LeanMathProofs.Range1401_1450.N1425

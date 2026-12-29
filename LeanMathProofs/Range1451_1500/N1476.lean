import Mathlib

namespace LeanMathProofs.Range1451_1500.N1476

-- Cosine rule: BC²=AB²+AC²−2 AB AC cos A.
theorem cosine_rule_iff (x : ℝ) (hx : 0<x) :
    (4:ℝ)^2=x^2+(x+2)^2-2*x*(x+2)*((x+8)/(2*x+4)) ↔ x=6 := by
  have hd : 2*x+4≠0 := by linarith
  constructor
  · intro h
    field_simp at h
    have h0 : (x-6)*(x+2)^2=0 := by nlinarith
    rcases mul_eq_zero.mp h0 with h1|h1
    · linarith
    · have : x+2=0 := pow_eq_zero h1
      linarith
  · rintro rfl; norm_num

#print axioms cosine_rule_iff

end LeanMathProofs.Range1451_1500.N1476

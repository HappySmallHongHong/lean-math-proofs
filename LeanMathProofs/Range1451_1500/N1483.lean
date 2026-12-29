import Mathlib

namespace LeanMathProofs.Range1451_1500.N1483

-- Similar triangles give DE/BC=AE/AC, with AC=AE+EC.
theorem similarity_solution (x : ℝ) (hx : 0<x) :
    1/6=x/(x+(x^2+4)) ↔ x=1 ∨ x=4 := by
  have hd : x+(x^2+4)≠0 := by nlinarith
  constructor
  · intro h
    field_simp at h
    have h0 : (x-1)*(x-4)=0 := by nlinarith
    exact (mul_eq_zero.mp h0).imp (fun h => by linarith) (fun h => by linarith)
  · rintro (rfl|rfl) <;> norm_num

#print axioms similarity_solution

end LeanMathProofs.Range1451_1500.N1483

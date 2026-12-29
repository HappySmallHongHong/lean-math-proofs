import Mathlib

namespace LeanMathProofs.Range1451_1500.N1484

-- The horizontal chords of one circle have a shared x midpoint.
theorem chord_length (c y z r e : ℝ)
    (hA : (4-c)^2+y^2=r^2) (hG : (9-c)^2+y^2=r^2)
    (hE : (3-c)^2+z^2=r^2) (hF : (e-c)^2+z^2=r^2) (hEF : 3<e) :
    e-3=7 := by
  have hc : c=13/2 := by nlinarith
  rw [hc] at hE hF
  have h0 : (e-3)*(e-10)=0 := by nlinarith
  rcases mul_eq_zero.mp h0 with h0|h0 <;> linarith
theorem chord_witness :
    ∃ c y z r e : ℝ, (4-c)^2+y^2=r^2 ∧ (9-c)^2+y^2=r^2 ∧
     (3-c)^2+z^2=r^2 ∧ (e-c)^2+z^2=r^2 ∧ 3<e := by
  refine ⟨13/2,Real.sqrt 6,0,7/2,10,?_⟩
  have h : (Real.sqrt 6)^2=6 := Real.sq_sqrt (by norm_num)
  exact ⟨by nlinarith,by nlinarith,by norm_num,by norm_num,by norm_num⟩

#print axioms chord_length
#print axioms chord_witness

end LeanMathProofs.Range1451_1500.N1484

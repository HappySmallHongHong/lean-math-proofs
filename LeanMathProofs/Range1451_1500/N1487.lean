import Mathlib

namespace LeanMathProofs.Range1451_1500.N1487

theorem quadratic_a (x : ℝ) : (x+3)*(x-6)= -14 ↔ x= -1 ∨ x=4 := by
  constructor
  · intro h
    have h' : (x+1)*(x-4)=0 := by nlinarith
    exact (mul_eq_zero.mp h').imp (fun h => by linarith) (fun h => by linarith)
  · rintro (rfl|rfl) <;> norm_num
theorem exponential_b (x : ℝ) : (2:ℝ)^(2*x)-3*(2:ℝ)^x-4=0 ↔ x=2 := by
  constructor
  · intro h
    rw [show 2*x=x+x by ring, Real.rpow_add (by norm_num : (0:ℝ)<2)] at h
    have hf : ((2:ℝ)^x-4)*((2:ℝ)^x+1)=0 := by nlinarith
    have hp : 0 < (2:ℝ)^x := Real.rpow_pos_of_pos (by norm_num) _
    rcases mul_eq_zero.mp hf with hf|hf
    · have he : (2:ℝ)^x=(2:ℝ)^(2:ℝ) := by norm_num; linarith
      exact (Real.rpow_right_inj (by norm_num : (0:ℝ)<2) (by norm_num : (2:ℝ)≠1)).mp he
    · linarith
  · rintro rfl; norm_num
theorem quartic_c (x : ℝ) :
    (x^2-3*x)^2=4-3*(3*x-x^2) ↔
    x= -1 ∨ x=4 ∨ x=(3-Real.sqrt 5)/2 ∨ x=(3+Real.sqrt 5)/2 := by
  have hs : (Real.sqrt 5)^2=5 := Real.sq_sqrt (by norm_num)
  constructor
  · intro h
    have h0 : (x^2-3*x-4)*(x^2-3*x+1)=0 := by nlinarith
    rcases mul_eq_zero.mp h0 with ha|ha
    · have hb : (x+1)*(x-4)=0 := by nlinarith
      rcases mul_eq_zero.mp hb with hb|hb
      · left; linarith
      · right; left; linarith
    · have hb : (2*x-3-Real.sqrt 5)*(2*x-3+Real.sqrt 5)=0 := by nlinarith
      rcases mul_eq_zero.mp hb with hb|hb
      · right; right; right; linarith
      · right; right; left; linarith
  · rintro (rfl|rfl|rfl|rfl)
    · norm_num
    · norm_num
    · have hf : ((3-Real.sqrt 5)/2)^2-3*((3-Real.sqrt 5)/2)= -1 := by nlinarith
      nlinarith [congrArg (fun t : ℝ => t^2) hf]
    · have hf : ((3+Real.sqrt 5)/2)^2-3*((3+Real.sqrt 5)/2)= -1 := by nlinarith
      nlinarith [congrArg (fun t : ℝ => t^2) hf]

#print axioms quadratic_a
#print axioms exponential_b
#print axioms quartic_c

end LeanMathProofs.Range1451_1500.N1487

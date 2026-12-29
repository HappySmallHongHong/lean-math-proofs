import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Real.Pi.Bounds
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
/-!
# Euclid 2018 Q5(b)
Source: https://cemc.uwaterloo.ca/sites/default/files/documents/2018/2018EuclidContest.html
Sector AOB has radius 18 and is one-sixth of a circle, so central angle
π/3. A cut AP to P on OB divides its area in half exactly when triangle
AOP has area π*18²/12; its area is 18*t*sin(π/3)/2 for t=OP∈[0,18].
-/
namespace LeanMathProofs.Range0201_0250.N0240
open Real
def Config (t : ℝ) : Prop := 0≤t ∧ t≤18 ∧ 18*t*sin (π/3)/2=π*18^2/12
theorem length_iff (t : ℝ) : Config t ↔ t=2*Real.sqrt 3*π := by
  have hs : (Real.sqrt (3:ℝ))^2=3 := Real.sq_sqrt (by norm_num)
  have hsp : 0<Real.sqrt (3:ℝ) := Real.sqrt_pos.2 (by norm_num)
  have hp := Real.pi_pos
  have hup : Real.sqrt (3:ℝ)<2 := by nlinarith
  constructor
  · rintro ⟨_,_,he⟩
    rw [Real.sin_pi_div_three] at he
    have hmul : Real.sqrt 3*(t-2*Real.sqrt 3*π)=0 := by
      nlinarith [congrArg (fun x : ℝ => x*π) hs]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (ne_of_gt hsp))
  · rintro rfl
    refine ⟨by positivity,?_,?_⟩
    · have hpi : π<4 := Real.pi_lt_four
      nlinarith [mul_lt_mul_of_pos_right hup hp]
    · rw [Real.sin_pi_div_three]
      nlinarith [congrArg (fun x : ℝ => x*π) hs]
#print axioms length_iff
end LeanMathProofs.Range0201_0250.N0240

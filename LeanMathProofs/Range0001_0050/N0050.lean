import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
/-!
# Euclid 2021 Q3(c): area determined from vertex and intercepts
Source: https://cemc.uwaterloo.ca/sites/default/files/documents/2021/2021EuclidContest.html
The vertex V=(1,18) lies on y=-2x²+4x+c, the y-intercept is D=(0,c),
and E=(e,0), F=(f,0) are the distinct x-intercepts, ordered e<f.
Because the leading coefficient is -2 and linear coefficient is 4,
the vertex's x-coordinate is already forced to be 1.
-/
namespace LeanMathProofs.Range0001_0050.N0050
def Config (c e f : ℝ) : Prop :=
  (18:ℝ)=-2*1^2+4*1+c ∧ -2*e^2+4*e+c=0 ∧
  -2*f^2+4*f+c=0 ∧ e<f
theorem triangle_area (c e f : ℝ) (h : Config c e f) :
    (f-e)*|c|/2=48 := by
  rcases h with ⟨hv,he,hf,hef⟩
  have hc : c=16 := by linarith
  rw [hc] at he hf
  have h1 : (e-4)*(e+2)=0 := by nlinarith
  have h2 : (f-4)*(f+2)=0 := by nlinarith
  have hev : e = -2 := by
    rcases mul_eq_zero.mp h1 with h | h
    · rcases mul_eq_zero.mp h2 with k | k <;> linarith
    · linarith
  have hfv : f=4 := by
    rcases mul_eq_zero.mp h2 with h | h <;> linarith
  rw [hc,hev,hfv]
  norm_num
theorem config_exists : ∃ c e f : ℝ, Config c e f := by
  refine ⟨16,-2,4,?_⟩
  norm_num [Config]
#print axioms triangle_area
#print axioms config_exists
end LeanMathProofs.Range0001_0050.N0050

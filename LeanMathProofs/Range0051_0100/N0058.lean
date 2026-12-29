import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
/-!
# Euclid 2025 Q6(b): right quadrilateral projection
Source: https://cemc.uwaterloo.ca/sites/default/files/documents/2025/2025EuclidContest.html
Normalize A=(0,0), D=(52,0), C=(52,39); reflection allows C above AD.
B=(x,y), with lengths AB=56, BC=33 and angle ABC right. The perpendicular
foot P=(x,0) is on AD. We make no assumption on the sign of y.
-/
namespace LeanMathProofs.Range0051_0100.N0058
def Config (x y : ℝ) : Prop :=
  0 ≤ x ∧ x ≤ 52 ∧ x^2+y^2=56^2 ∧ (x-52)^2+(y-39)^2=33^2 ∧
  (-x)*(52-x)+(-y)*(39-y)=0
theorem projection_length (x y : ℝ) (h : Config x y) : |y|=672/13 := by
  rcases h with ⟨_,hxmax,hab,hbc,_⟩
  have hlinear : 104*x+78*y=6272 := by nlinarith
  have hx : x=(6272-78*y)/104 := by linarith
  rw [hx] at hab
  have hf : (13*y-672)*(325*y-2016)=0 := by linear_combination 2704*hab
  rcases mul_eq_zero.mp hf with h1 | h2
  · have hy : y=672/13 := by linarith
    rw [hy]
    norm_num
  · exfalso
    linarith
theorem config_exists : ∃ x y : ℝ, Config x y := by
  refine ⟨280/13,672/13,?_⟩
  norm_num [Config]
#print axioms projection_length
#print axioms config_exists
end LeanMathProofs.Range0051_0100.N0058

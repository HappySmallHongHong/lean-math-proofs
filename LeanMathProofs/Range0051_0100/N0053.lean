import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
/-!
# Euclid 2022 Q8(a): parabola-line intersection area
Source: https://cemc.uwaterloo.ca/sites/default/files/documents/2022/2022EuclidContest.html
The vertex is V=(0,2). The distinct x-coordinates x<y of B,C
satisfy ax²+2=-x+4a and ay²+2=-y+4a. Their y-coordinates follow
from the line. The absolute determinant divided by two is the area.
-/
namespace LeanMathProofs.Range0051_0100.N0053
def Config (a x y : ℝ) : Prop :=
  1/2<a ∧ x<y ∧ a*x^2+2=-x+4*a ∧ a*y^2+2=-y+4*a ∧
  |x*(-y+4*a-2)-y*(-x+4*a-2)|/2=72/5
theorem parameter_value (a x y : ℝ) (h : Config a x y) : a=5/2 := by
  rcases h with ⟨ha,hxy,hx,hy,harea⟩
  have hxf : (x+2)*(a*x-2*a+1)=0 := by linear_combination hx
  have hyf : (y+2)*(a*y-2*a+1)=0 := by linear_combination hy
  have hxv : x = -2 := by
    rcases mul_eq_zero.mp hxf with h1 | h1
    · linarith
    rcases mul_eq_zero.mp hyf with h2 | h2
    · have hxpos : 0<x := by
        by_contra! hn
        have hh : a*x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hn
        linarith
      linarith
    · have hneq : a*(x-y) ≠ 0 :=
        mul_ne_zero (ne_of_gt (by linarith)) (sub_ne_zero.mpr (ne_of_lt hxy))
      exfalso
      apply hneq
      nlinarith
  have hyrel : a*y-2*a+1=0 := by
    have hneq : y+2 ≠ 0 := ne_of_gt (by linarith)
    exact (mul_eq_zero.mp hyf).resolve_left hneq
  have hdet : x*(-y+4*a-2)-y*(-x+4*a-2)=(x-y)*(4*a-2) := by ring
  have hneg : (x-y)*(4*a-2)<0 := mul_neg_of_neg_of_pos (by linarith) (by linarith)
  rw [hdet,abs_of_neg hneg,hxv] at harea
  have hh : (y+2)*(2*a-1)=72/5 := by nlinarith
  have hp : 40*a^2-102*a+5=0 := by
    linear_combination 5*a*hh - 5*(2*a-1)*hyrel
  have hf : (2*a-5)*(20*a-1)=0 := by nlinarith
  have hne : 20*a-1 ≠ 0 := ne_of_gt (by linarith)
  have hzero := (mul_eq_zero.mp hf).resolve_right hne
  linarith
theorem config_exists : ∃ a x y : ℝ, Config a x y := by
  refine ⟨5/2,-2,8/5,?_⟩
  norm_num [Config]
  rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 144/5)]
  norm_num
#print axioms parameter_value
#print axioms config_exists
end LeanMathProofs.Range0051_0100.N0053

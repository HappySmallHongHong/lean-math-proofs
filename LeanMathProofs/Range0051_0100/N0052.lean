import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
/-!
# Euclid 2022 Q7(b): cosine configuration and length AB
Source: https://cemc.uwaterloo.ca/sites/default/files/documents/2022/2022EuclidContest.html
Normalize C=(0,0), D=(1,0), B=(-2,0); A=(x,y). Let AC=a, AD=d,
AB=b. The positive distances satisfy their squared coordinate
formulas, length ratio 4a=3d, and cosine x/a=-3/5.
-/
namespace LeanMathProofs.Range0051_0100.N0052
def Config (x y a d b : ℝ) : Prop :=
  0<a ∧ 0<d ∧ 0<b ∧ y≠0 ∧ a^2=x^2+y^2 ∧
  d^2=(x-1)^2+y^2 ∧ b^2=(x+2)^2+y^2 ∧ 4*a=3*d ∧ 5*x=-3*a
theorem length_AB (x y a d b : ℝ) (h : Config x y a d b) : b=13/7 := by
  rcases h with ⟨ha,_,hb,_,h1,h2,h3,hr,hc⟩
  have hdx : d=4*a/3 := by linarith
  have hx : x=-3*a/5 := by linarith
  rw [hdx] at h2
  have hd : (4*a/3)^2=a^2+1-2*x := by nlinarith
  rw [hx] at hd
  have hf : (7*a-15)*(5*a+3)=0 := by linear_combination 45*hd
  -- The polynomial above is 35a²-54a-45.
  have hpos : 5*a+3 ≠ 0 := ne_of_gt (by linarith)
  have ha' : a=15/7 := by
    have hz := (mul_eq_zero.mp hf).resolve_right hpos
    linarith
  have hxb : x=-9/7 := by linarith
  have hbsq : b^2=a^2+4*x+4 := by nlinarith
  rw [ha',hxb] at hbsq
  have hfb : (b-13/7)*(b+13/7)=0 := by nlinarith
  have hneq : b+13/7 ≠ 0 := ne_of_gt (by linarith)
  have hzero := (mul_eq_zero.mp hfb).resolve_right hneq
  linarith
theorem config_exists : ∃ x y a d b : ℝ, Config x y a d b := by
  refine ⟨-9/7,12/7,15/7,20/7,13/7,?_⟩
  norm_num [Config]
#print axioms length_AB
#print axioms config_exists
end LeanMathProofs.Range0051_0100.N0052

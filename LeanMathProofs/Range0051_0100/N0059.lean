import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
/-!
# Euclid 2026 Q3(c): parabola intercept triangle
Source: https://cemc.uwaterloo.ca/sites/default/files/documents/2026/2026EuclidContest.html
P=(10,0), Q=(q,0), q≠10, R=(0,c); the two x-intercepts satisfy the
given polynomial. Triangle PQR has base |10-q| and height |c|.
-/
namespace LeanMathProofs.Range0051_0100.N0059
def Config (c q : ℝ) : Prop :=
  -(10:ℝ)^2+7*10+c=0 ∧ -q^2+7*q+c=0 ∧ q ≠ 10
theorem intercept_area (c q : ℝ) (h : Config c q) :
    |10-q| * |c| / 2=195 := by
  rcases h with ⟨hp,hq,hne⟩
  have hc : c=30 := by linarith
  rw [hc] at hq
  have hf : (q-10)*(q+3)=0 := by nlinarith
  have hz := (mul_eq_zero.mp hf).resolve_left (sub_ne_zero.mpr hne)
  have qv : q = -3 := by linarith
  rw [hc,qv]
  norm_num
theorem config_exists : ∃ c q : ℝ, Config c q := by
  refine ⟨30,-3,?_⟩
  norm_num [Config]
#print axioms intercept_area
#print axioms config_exists
end LeanMathProofs.Range0051_0100.N0059

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
/-!
# Euclid 2024 Q4(b): intersecting lines and triangle area
Source: https://cemc.uwaterloo.ca/sites/default/files/documents/2024/2024EuclidContest.html
A=(2,0), B=(0,6), D=(0,1) are forced by the line intercepts. C=(x,y)
lies on both lines. The area condition uses the determinant formula.
-/
namespace LeanMathProofs.Range0051_0100.N0056
noncomputable def triArea (ax ay bx bY cx cy : ℝ) : ℝ :=
  |(bx-ax)*(cy-ay) - (bY-ay)*(cx-ax)| / 2
def Config (m x y : ℝ) : Prop :=
  0 < m ∧ y = -3*x+6 ∧ y = m*x+1 ∧
  triArea 2 0 x y 0 1 = triArea 2 0 0 6 0 0 / 2
theorem coordinates (m x y : ℝ) (h : Config m x y) :
    x = 4/5 ∧ y = 18/5 := by
  rcases h with ⟨hm,hline1,hline2,harea⟩
  have hmx : (m+3)*x=5 := by nlinarith
  have hx : 0 < x := by
    by_contra! hnon
    have hmul : (m+3)*x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hnon
    linarith
  have hx2 : x < 2 := by nlinarith [mul_pos hm hx]
  have hpos : 0 ≤ (x-2)*(1-0) - (y-0)*(0-2) := by linarith
  unfold triArea at harea
  rw [abs_of_nonneg hpos] at harea
  norm_num at harea
  constructor <;> linarith
theorem config_exists : ∃ m x y : ℝ, Config m x y := by
  refine ⟨13/4,4/5,18/5,?_⟩
  norm_num [Config,triArea]
#print axioms coordinates
#print axioms config_exists
end LeanMathProofs.Range0051_0100.N0056

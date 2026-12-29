import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
/-!
# Euclid 2025 Q4(b): rectangle and intersecting line segments
Source: https://cemc.uwaterloo.ca/sites/default/files/documents/2025/2025EuclidContest.html
After a rigid motion, D=(0,0), A=(0,18), B=(24,18), C=(24,0),
E=(24,6). F=(x,y) is on DE and AC. Its distance from C is d.
-/
namespace LeanMathProofs.Range0051_0100.N0057
def Config (x y d : ℝ) : Prop :=
  0 ≤ x ∧ x ≤ 24 ∧ y = x/4 ∧ y = 18-3*x/4 ∧
  0 ≤ d ∧ d^2=(24-x)^2+y^2
theorem length_CF (x y d : ℝ) (h : Config x y d) : d=15/2 := by
  rcases h with ⟨_,_,h1,h2,hd,hsq⟩
  have hx : x=18 := by linarith
  have hy : y=9/2 := by linarith
  rw [hx,hy] at hsq
  have hf : (d-15/2)*(d+15/2)=0 := by nlinarith
  have hneq : d+15/2 ≠ 0 := ne_of_gt (by linarith)
  have heq := (mul_eq_zero.mp hf).resolve_right hneq
  linarith
theorem config_exists : ∃ x y d : ℝ, Config x y d := by
  refine ⟨18,9/2,15/2,?_⟩
  norm_num [Config]
#print axioms length_CF
#print axioms config_exists
end LeanMathProofs.Range0051_0100.N0057

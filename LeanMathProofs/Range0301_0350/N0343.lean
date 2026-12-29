import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
/-!
# CIMC 2024 B1(c)
Source: https://cemc.uwaterloo.ca/sites/default/files/documents/2025/2024CIMC.html
P=(28,4), Q=(c,c), R=(25,c+2), S=(2c,c), c>0 integral.
The horizontal diagonal QS has length c; heights of triangles PQS
and RQS are |c-4| and 2. The two areas add as stipulated.
Even allowing all positive real c in the formula, the unique
solution to area 180 is c=20.
-/
namespace LeanMathProofs.Range0301_0350.N0343
noncomputable def area (c : ℝ) : ℝ := c*(|c-4|+2)/2
theorem coordinate_iff (c : ℝ) (hc : 0<c) : area c=180 ↔ c=20 := by
  constructor
  · intro he
    unfold area at he
    by_cases h : 4≤c
    · rw [abs_of_nonneg (sub_nonneg.mpr h)] at he
      have hf : (c-20)*(c+18)=0 := by nlinarith
      rcases mul_eq_zero.mp hf with hf|hf <;> linarith
    · rw [abs_of_neg (by linarith)] at he
      nlinarith [mul_nonneg hc.le (show 0≤4-c by linarith),sq_nonneg c]
  · rintro rfl
    norm_num [area]
-- The diagram has P below QS and R above QS, so c>4.
theorem diagram_integer_iff (c : ℕ) (hc : 4<c) :
    area (c:ℝ)=180 ↔ c=20 := by
  have hp : (0:ℝ)<c := by exact_mod_cast (show 0<c by omega)
  rw [coordinate_iff (c:ℝ) hp]
  norm_cast
#print axioms coordinate_iff
#print axioms diagram_integer_iff
end LeanMathProofs.Range0301_0350.N0343

import Mathlib

open scoped BigOperators
namespace LeanMathProofs.Range1501_1550.N1548

-- Smirnov, DML 18 (2026) p.102, inequalities (6).
theorem defect_radical_comparisons :
    let α : ℝ := Real.sqrt 2 - Real.sqrt 5 / 2
    let β : ℝ := Real.sqrt 2 - Real.sqrt 10 / 3
    let γ : ℝ := Real.sqrt 2 - Real.sqrt 13 / 3
    α > γ ∧ 2*γ > β ∧ 2*α > β+γ := by
  dsimp
  have h2 := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  have h5 := Real.sq_sqrt (by norm_num : (0:ℝ)≤5)
  have h10 := Real.sq_sqrt (by norm_num : (0:ℝ)≤10)
  have h13 := Real.sq_sqrt (by norm_num : (0:ℝ)≤13)
  have p2 := Real.sqrt_nonneg (2:ℝ)
  have p5 := Real.sqrt_nonneg (5:ℝ)
  have p10 := Real.sqrt_nonneg (10:ℝ)
  have p13 := Real.sqrt_nonneg (13:ℝ)
  have a2 : (1414:ℝ)/1000 < Real.sqrt 2 := by nlinarith
  have b2 : Real.sqrt 2 < (1415:ℝ)/1000 := by nlinarith
  have a5 : (2236:ℝ)/1000 < Real.sqrt 5 := by nlinarith
  have b5 : Real.sqrt 5 < (2237:ℝ)/1000 := by nlinarith
  have a10 : (3162:ℝ)/1000 < Real.sqrt 10 := by nlinarith
  have b10 : Real.sqrt 10 < (3163:ℝ)/1000 := by nlinarith
  have a13 : (3605:ℝ)/1000 < Real.sqrt 13 := by nlinarith
  have b13 : Real.sqrt 13 < (3606:ℝ)/1000 := by nlinarith
  constructor
  · linarith
  constructor <;> linarith

#print axioms defect_radical_comparisons

end LeanMathProofs.Range1501_1550.N1548

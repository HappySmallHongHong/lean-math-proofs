import Mathlib
/-! Lin–Liu DML15 (2025), ABS spectral radius, p60–62 definition and cycle value. Actual cycle C4 weighted matrix and triangle with attached leaf; strict mean row-weight comparison via positive roots, not full unicyclic maximum. -/
namespace LeanMathProofs.Range1901_1950.N1934
open Matrix
noncomputable def weight (x y : ℝ) := Real.sqrt ((x+y-2)/(x+y))
theorem sqrt_half : Real.sqrt (1/2:ℝ)=Real.sqrt 2/2 := by
 apply (Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by positivity)).2
 have h := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
 nlinarith
theorem cycle_weight : weight 2 2=Real.sqrt 2/2 := by
 have h : (2+2-2:ℝ)/(2+2)=1/2 := by norm_num
 unfold weight; rw [h,sqrt_half]
noncomputable def triLeafAverage : ℝ := weight 3 2+weight 2 2
theorem branch_average : (2*weight 3 2 + weight 2 2 + weight 3 1)/2=triLeafAverage := by unfold triLeafAverage weight; norm_num; ring
theorem strict_average : Real.sqrt 2<triLeafAverage := by
 unfold triLeafAverage
 rw [cycle_weight]
 have h : Real.sqrt (1/2:ℝ)<Real.sqrt (3/5:ℝ) := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
 have h2 : weight 3 2=Real.sqrt (3/5:ℝ) := by norm_num [weight]
 rw [h2]; rw [sqrt_half] at h; linarith
noncomputable def cycle : Matrix (Fin 4) (Fin 4) ℝ := !![0,weight 2 2,0,weight 2 2;weight 2 2,0,weight 2 2,0;0,weight 2 2,0,weight 2 2;weight 2 2,0,weight 2 2,0]
theorem cycle_pair : cycle.mulVec ![1,1,1,1]=Real.sqrt 2 • ![1,1,1,1] ∧ cycle.mulVec ![1,-1,1,-1]=(-Real.sqrt 2) • ![1,-1,1,-1] := by
 constructor <;> ext i <;> fin_cases i <;> simp [cycle,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,cycle_weight] <;> ring
#print axioms LeanMathProofs.Range1901_1950.N1934.sqrt_half
#print axioms LeanMathProofs.Range1901_1950.N1934.cycle_weight
#print axioms LeanMathProofs.Range1901_1950.N1934.branch_average
#print axioms LeanMathProofs.Range1901_1950.N1934.strict_average
#print axioms LeanMathProofs.Range1901_1950.N1934.cycle_pair
end LeanMathProofs.Range1901_1950.N1934

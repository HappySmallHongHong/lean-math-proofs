import Mathlib
namespace LeanMathProofs.Range1551_1600.N1582
def chance (a b c d : ℝ) := (a+b)*(a+c)+(c+d)*(b+d)
theorem chanceDecomposition (a b c d : ℝ) (h : a+b+c+d=1) :
    2*chance a b c d = 1+(a-d)^2-(b-c)^2 := by
  unfold chance
  linear_combination (a+b+c+d+1)*h
theorem kappaDecomposition (a b c d : ℝ) (h : a+b+c+d=1)
    (hc : 1-chance a b c d ≠ 0) :
    (a+d-chance a b c d)/(1-chance a b c d) =
      (2*(a+d)-1-(a-d)^2+(b-c)^2)/(1-(a-d)^2+(b-c)^2) := by
  have h1 := chanceDecomposition a b c d h
  have hden : 1-(a-d)^2+(b-c)^2 = 2*(1-chance a b c d) := by linarith
  have hnum : 2*(a+d)-1-(a-d)^2+(b-c)^2 = 2*(a+d-chance a b c d) := by linarith
  rw [hden,hnum]
  field_simp
  ring
theorem biasMonotonicity (P I B C : ℝ) (hP : P≤1) (hBC : B≤C)
    (hB : 0<1-I+B) (hC : 0<1-I+C) :
    (2*P-1-I+B)/(1-I+B) ≤ (2*P-1-I+C)/(1-I+C) := by
  rw [div_le_div_iff₀ hB hC]
  have h := mul_nonneg (sub_nonneg.mpr hP) (sub_nonneg.mpr hBC)
  nlinarith
#print axioms chanceDecomposition
#print axioms kappaDecomposition
#print axioms biasMonotonicity
end LeanMathProofs.Range1551_1600.N1582

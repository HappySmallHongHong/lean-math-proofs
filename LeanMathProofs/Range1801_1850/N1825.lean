import Mathlib

/- KapurThreeBin — Kapur Sahoo Wong 1985 original printed278 Eqs17-19 (PDFp6 visual)
Three-bin Kapur conditional-entropy split with actual counts1,2,2; strict entropy preference based on 27<32 and opposite Otsu preference; no image segmentation performance claim.
https://bdt.semi.ac.cn/download/0.8312537988304992.pdf -/
set_option autoImplicit false
noncomputable section
namespace LeanMathProofs.Range1801_1850.N1825
def entropy2 (a b : ℝ) := -(a/(a+b))*Real.log (a/(a+b))-(b/(a+b))*Real.log (b/(a+b))
def otsuLeft (a b c : ℝ) := a*(b+c)/(a+b+c)^2*((b+2*c)/(b+c))^2
def otsuRight (a b c : ℝ) := (a+b)*c/(a+b+c)^2*(2-b/(a+b))^2
theorem balanced_pair : entropy2 2 2=Real.log 2 := by
 unfold entropy2
 norm_num
 rw [show (1/2:ℝ)=2⁻¹ by norm_num,Real.log_inv]
 ring
theorem unbalanced_pair : entropy2 1 2=Real.log 3-(2/3)*Real.log 2 := by
 unfold entropy2
 norm_num
 rw [Real.log_div (by norm_num : (1:ℝ)≠0) (by norm_num : (3:ℝ)≠0),
   Real.log_div (by norm_num : (2:ℝ)≠0) (by norm_num : (3:ℝ)≠0),Real.log_one]
 ring
theorem entropy_preference : entropy2 1 2 < entropy2 2 2 := by
 rw [balanced_pair,unbalanced_pair]
 have h : Real.log ((3:ℝ)^3) < Real.log ((2:ℝ)^5) :=
   Real.strictMonoOn_log (by norm_num) (by norm_num) (by norm_num)
 rw [Real.log_pow,Real.log_pow] at h
 norm_num at h
 linarith
theorem opposite_otsu : otsuLeft 1 2 2=9/25 ∧ otsuRight 1 2 2=32/75 ∧ otsuLeft 1 2 2<otsuRight 1 2 2 := by
 norm_num [otsuLeft,otsuRight]
#print axioms balanced_pair
#print axioms unbalanced_pair
#print axioms entropy_preference
#print axioms opposite_otsu
end LeanMathProofs.Range1801_1850.N1825

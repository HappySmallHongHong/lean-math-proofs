import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
/-!
# Euclid 2011 Q10(c)
Source: https://cemc.uwaterloo.ca/sites/default/files/documents/2011/2011EuclidContest.pdf
Find one triangle with positive integer sides a=BC,b=CA,c=AB and
positive area satisfying (a²-b²)(a²-b²+ac)=b²c².
The witness (144,135,31) obeys the strict triangle inequalities. Its
coordinates B=(0,0), C=(a,0), A=(x,y), y>0, certify Euclidean side
lengths and strictly positive area a*y/2, not just the polynomial.
-/
namespace LeanMathProofs.Range0201_0250.N0237
theorem integer_triangle_exists :
    ∃ (a b c : ℕ) (x y : ℝ),
      0<a ∧ 0<b ∧ 0<c ∧ 0<y ∧
      x^2+y^2=(c:ℝ)^2 ∧ (x-(a:ℝ))^2+y^2=(b:ℝ)^2 ∧
      0<(a:ℝ)*y/2 ∧
      ((a:ℤ)^2-(b:ℤ)^2)*((a:ℤ)^2-(b:ℤ)^2+(a:ℤ)*c)=(b:ℤ)^2*c^2 := by
  have hs : (Real.sqrt (264275:ℝ))^2=264275 := Real.sq_sqrt (by norm_num)
  have hp : 0<Real.sqrt (264275:ℝ) := Real.sqrt_pos.2 (by norm_num)
  refine ⟨144,135,31,217/18,Real.sqrt 264275/18,
    by norm_num,by norm_num,by norm_num,by positivity,?_,?_,by positivity,by norm_num⟩
  · nlinarith only [hs]
  · nlinarith only [hs]
#print axioms integer_triangle_exists
end LeanMathProofs.Range0201_0250.N0237

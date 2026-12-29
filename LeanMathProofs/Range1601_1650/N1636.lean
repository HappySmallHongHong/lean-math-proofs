import Mathlib
noncomputable section
namespace LeanMathProofs.Range1601_1650.N1636

-- Johnson SU normal-score transform and quantile map; no normal CDF assumed.
def normalScore (a b x : ℝ) := a+b*Real.arsinh x
def quantileFromScore (a b z : ℝ) := Real.sinh ((z-a)/b)
theorem inverse_score (a b z : ℝ) (hb : b≠0) :
    normalScore a b (quantileFromScore a b z)=z := by
  unfold normalScore quantileFromScore
  rw [Real.arsinh_sinh]
  field_simp [hb]
theorem inverse_quantile (a b x : ℝ) (hb : b≠0) :
    quantileFromScore a b (normalScore a b x)=x := by
  unfold normalScore quantileFromScore
  rw [show (a+b*Real.arsinh x-a)/b=Real.arsinh x by field_simp [hb]]
  exact Real.sinh_arsinh x
theorem monotone_score (a b x y : ℝ) (hb : 0 < b) (hxy : x < y) :
    normalScore a b x < normalScore a b y := by
  unfold normalScore
  have h := Real.arsinh_strictMono hxy
  nlinarith [mul_pos hb (sub_pos.2 h)]
#print axioms inverse_score
#print axioms inverse_quantile
#print axioms monotone_score
end LeanMathProofs.Range1601_1650.N1636

import Mathlib
noncomputable section
namespace LeanMathProofs.Range1601_1650.N1639

-- GB2 quantile as a function of the supplied beta quantile z, not a claim about beta law itself.
def quantileFromBeta (a b z : ℝ) := b*(z/(1-z))^(1/a)
theorem complementary_quantile_reciprocal (a b z : ℝ) (hb : 0<b) (hz : 0<z) (hz1 : z<1) :
    quantileFromBeta a b z * quantileFromBeta a (1/b) (1-z)=1 := by
  have h1 : 0<1-z := sub_pos.2 hz1
  have ha1 : 0≤z/(1-z) := by positivity
  have ha2 : 0≤(1-z)/z := by positivity
  have he : z/(1-z)*((1-z)/z)=1 := by field_simp [ne_of_gt hz,ne_of_gt h1]
  unfold quantileFromBeta
  rw [show 1-(1-z)=z by ring]
  calc
    _ = (b*(1/b))*((z/(1-z))^(1/a)*((1-z)/z)^(1/a)) := by ring
    _ = 1 := by rw [← Real.mul_rpow ha1 ha2,he,Real.one_rpow]; field_simp [ne_of_gt hb]
theorem half_beta_coordinate (a b : ℝ) : quantileFromBeta a b (1/2)=b := by
  unfold quantileFromBeta
  have h : (1/2:ℝ)/(1-1/2)=1 := by norm_num
  rw [h,Real.one_rpow,mul_one]
#print axioms complementary_quantile_reciprocal
#print axioms half_beta_coordinate
end LeanMathProofs.Range1601_1650.N1639

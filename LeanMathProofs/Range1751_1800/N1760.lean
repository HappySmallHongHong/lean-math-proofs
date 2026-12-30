import Mathlib

/- CovarianceIntersectionScalar — Norton MODSIM 2007 Connections and Differences between Covariance-Based and Ellipsoidal Estimation, p3 Eq(5),(6), CI original Julier Uhlmann DOI
Positive unequal standard deviations and interior weight; inverse-variance information mix, fused variance bounded by reported conservative variance for any unknown cross-covariance ≤uv; exact nonzero interior covariance and maximum-correlation witnesses. Pure scalar math.
https://mssanz.org.au/MODSIM07/papers/27_s28/ConnectionsAndDiffe_s28_Norton_.pdf -/

namespace LeanMathProofs.Range1751_1800.N1760
noncomputable section
-- Unknown cross-covariance; scalar information form.
-- Standard deviations u,v positive, actual covariance c ≤ u*v.
def info (w u v : ℝ) := w/u^2+(1-w)/v^2
def bound (w u v : ℝ) := 1 / info w u v
def coef1 (w u v : ℝ) := bound w u v*w/u^2
def coef2 (w u v : ℝ) := bound w u v*(1-w)/v^2
def actual (w u v c : ℝ) := (coef1 w u v)^2*u^2+(coef2 w u v)^2*v^2+
 2*coef1 w u v*coef2 w u v*c
theorem conservative (w u v c : ℝ) (hw : 0<w) (hw1 : w<1) (hu : 0<u) (hv : 0<v)
 (hc : c≤u*v) : actual w u v c ≤ bound w u v := by
 have h1 : 0<1-w := by linarith
 have hi : 0 < info w u v := by unfold info; positivity
 let B:=bound w u v
 have hb : 0<B := by change 0 < 1 / info w u v; exact one_div_pos.mpr hi
 have ha : 0<coef1 w u v := by unfold coef1; change 0<B*w/u^2; positivity
 have hbb : 0<coef2 w u v := by unfold coef2; change 0<B*(1-w)/v^2; positivity
 have hcov := mul_nonneg (show 0≤2*coef1 w u v*coef2 w u v by positivity) (sub_nonneg.mpr hc)
 have hdiff : bound w u v-actual w u v (u*v)=
   B^2*w*(1-w)*(1/u-1/v)^2 := by
   unfold actual coef1 coef2
   change B-((B*w/u^2)^2*u^2+(B*(1-w)/v^2)^2*v^2+2*(B*w/u^2)*(B*(1-w)/v^2)*(u*v))= _
   have he : B*(w/u^2+(1-w)/v^2)=1 := by
    dsimp [B,bound,info]; exact div_mul_cancel₀ 1 (ne_of_gt hi)
   have hE : B=B^2*(w/u^2+(1-w)/v^2) := by calc
      B=B*1 := by ring
      _=B*(B*(w/u^2+(1-w)/v^2)) := by rw [he]
      _=B^2*(w/u^2+(1-w)/v^2) := by ring
   calc
     B-((B*w/u^2)^2*u^2+(B*(1-w)/v^2)^2*v^2+2*(B*w/u^2)*(B*(1-w)/v^2)*(u*v)) =
      B^2*(w/u^2+(1-w)/v^2)-((B*w/u^2)^2*u^2+(B*(1-w)/v^2)^2*v^2+2*(B*w/u^2)*(B*(1-w)/v^2)*(u*v)) := by rw [←hE]
     _=B^2*w*(1-w)*(1/u-1/v)^2 := by field_simp;ring
 have hp : 0≤B^2*w*(1-w)*(1/u-1/v)^2 := by positivity
 have hmax : actual w u v c ≤ actual w u v (u*v) := by
  unfold actual
  nlinarith
 linarith
theorem unequal_witness : bound (1/2) 1 2=8/5 ∧ actual (1/2) 1 2 2=36/25 ∧
 actual (1/2) 1 2 2<bound (1/2) 1 2 := by norm_num [bound,info,actual,coef1,coef2]
theorem interior_covariance_witness :
 (1:ℝ)^2*(2:ℝ)^2-(1:ℝ)^2>0 ∧
 actual (1/2) 1 2 1=28/25 ∧ actual (1/2) 1 2 1<bound (1/2) 1 2 := by
 norm_num [actual,bound,info,coef1,coef2]
#print axioms interior_covariance_witness
#print axioms conservative
#print axioms unequal_witness
end
end LeanMathProofs.Range1751_1800.N1760

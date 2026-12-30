import Mathlib

/- CookDistanceScalarRegression — Cook 1977 Technometrics19 pp15–18, definition; NIST Regression Diagnostics exact Cook formula
One-dimensional full-rank through-origin linear fit, exact normalized coefficient-displacement ↔ residual² × leverage/(1−leverage)², strict nonzero influence, actual 3-row example. No diagnostic threshold recommendation.
https://stat.cmu.edu/technometrics/70-79/VOL-19-01/v1901015.pdf -/

namespace LeanMathProofs.Range1751_1800.N1763
noncomputable section
-- Cook (1977); p=1 through-origin regression. Remaining design sum of
-- squares S, crossproduct T; deleted row x,y, full sample MSE m>0.
def fullBeta (S T x y : ℝ) := (T+x*y)/(S+x^2)
def removedBeta (S T : ℝ) := T/S
def residual (S T x y : ℝ) := y-x*fullBeta S T x y
def leverage (S x : ℝ) := x^2/(S+x^2)
def displacement (S T x y m : ℝ) :=
 (S+x^2)*(fullBeta S T x y-removedBeta S T)^2/m
def formula (S T x y m : ℝ) := (residual S T x y)^2/m*leverage S x/(1-leverage S x)^2
theorem exact_influence (S T x y m : ℝ) (hS : 0 < S) (hm : 0 < m) :
 displacement S T x y m=formula S T x y m := by
 have hD : 0 < S+x^2 := by positivity
 have he : 1-leverage S x=S/(S+x^2) := by
  unfold leverage
  field_simp
 unfold formula displacement
 rw [he]
 unfold residual leverage fullBeta removedBeta
 field_simp [ne_of_gt hS,ne_of_gt hm,ne_of_gt hD]
 ring
theorem strict_if (S T x y m : ℝ) (hS : 0 < S) (hm : 0 < m)
 (hx : x≠0) (hr : residual S T x y≠0) : 0 < displacement S T x y m := by
 rw [exact_influence S T x y m hS hm]
 have hD : 0 < S+x^2 := by positivity
 have hh : 0 < leverage S x := by unfold leverage;exact div_pos (sq_pos_of_ne_zero hx) hD
 have hh1 : leverage S x<1 := by unfold leverage;apply (div_lt_iff₀ hD).2;linarith
 unfold formula
 have hp := sq_pos_of_ne_zero hr
 have hp2 := sq_pos_of_ne_zero (show 1-leverage S x≠0 by linarith)
 positivity
-- Three rows (1,0), (1,2), (2,3); full slope 4/3, remaining slope 1,
-- MSE = ((4/3)^2+(2/3)^2+(1/3)^2)/(3-1)=7/6.
theorem data_witness : fullBeta 2 2 2 3=4/3 ∧
 displacement 2 2 2 3 (7/6)=4/7 ∧ formula 2 2 2 3 (7/6)=4/7 := by
 norm_num [displacement,formula,residual,leverage,fullBeta,removedBeta]
#print axioms exact_influence
#print axioms strict_if
#print axioms data_witness
end
end LeanMathProofs.Range1751_1800.N1763

import Mathlib
namespace LeanMathProofs.Range1701_1750.N1701
/- Barron (2019), universal robust loss formula at normalized z=x/c.
Exact alpha=-2 Geman–McClure and alpha=1 Charbonnier branches;
boundedness and comparison, no empirical application. -/
noncomputable def loss (a z : ℝ) : ℝ :=
  |a-2|/a * ((1+z^2/|a-2|)^(a/2)-1)
noncomputable def geman (z : ℝ) : ℝ := 2*z^2/(z^2+4)
noncomputable def charbonnier (z : ℝ) : ℝ := Real.sqrt (1+z^2)-1

theorem alpha_neg_two (z : ℝ) : loss (-2) z=geman z := by
  unfold loss geman
  norm_num [Real.rpow_neg_one]
  have h : z^2+4 ≠ 0 := by positivity
  have h' : 1+z^2/4 ≠ 0 := by positivity
  field_simp [h,h']
  ring_nf
  simp

theorem alpha_one (z : ℝ) : loss 1 z=charbonnier z := by
  unfold loss charbonnier
  norm_num [Real.sqrt_eq_rpow]

theorem geman_bounds (z : ℝ) : 0≤geman z ∧ geman z<2 := by
  unfold geman
  constructor
  · positivity
  · apply (div_lt_iff₀ (by positivity : 0<z^2+4)).mpr
    ring_nf
    linarith

theorem geman_comparison (z : ℝ) : geman z ≤ charbonnier z := by
  unfold geman charbonnier
  let r := Real.sqrt (1+z^2)
  have hr2 : r^2=1+z^2 := Real.sq_sqrt (by positivity)
  have hr : 1≤r := by
    have hn : 0≤r := Real.sqrt_nonneg _
    nlinarith
  apply (div_le_iff₀ (by positivity : 0<z^2+4)).mpr
  have hp : 0≤(r-1)^3 := pow_nonneg (sub_nonneg.mpr hr) _
  change 2*z^2 ≤ (r-1)*(z^2+4)
  nlinarith [congrArg (fun x : ℝ => (r-1)*x) hr2]

theorem symmetric_loss (a z : ℝ) : loss a (-z)=loss a z := by simp [loss]

#print axioms alpha_neg_two
#print axioms alpha_one
#print axioms geman_bounds
#print axioms geman_comparison
#print axioms symmetric_loss
end LeanMathProofs.Range1701_1750.N1701

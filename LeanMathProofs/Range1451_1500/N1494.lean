import Mathlib

/-! Efron and Tibshirani, Improvements on Cross-Validation: The .632+ Bootstrap Method,
JASA 92 (1997), §3, equations (24), (28)–(30), printed p552.
Source https://sites.stat.washington.edu/courses/stat527/s14/readings/EfronTibshirani_JASA_1997.pdf#page=6
The nonclipped regime err ≤ Err(1) ≤ gamma with err < gamma.
Exact rational coefficients, adaptive weight range, exact correction, and endpoints.
No theorem about unbiasedness or empirical performance. -/
namespace LeanMathProofs.Range1451_1500.N1494

noncomputable def relativeOverfit (err oob gamma : ℝ) := (oob-err)/(gamma-err)
noncomputable def weight (R : ℝ) := (79/125)/(1-(46/125)*R)
noncomputable def fixedEstimate (err oob : ℝ) := (46/125)*err+(79/125)*oob
noncomputable def adaptiveEstimate (err oob gamma : ℝ) :=
  (1-weight (relativeOverfit err oob gamma))*err +
    weight (relativeOverfit err oob gamma)*oob

theorem rate_bounds (err oob gamma : ℝ) (h1 : err ≤ oob) (h2 : oob ≤ gamma)
    (hg : err < gamma) :
    0 ≤ relativeOverfit err oob gamma ∧ relativeOverfit err oob gamma ≤ 1 := by
  unfold relativeOverfit
  have d : 0 < gamma-err := sub_pos.mpr hg
  exact ⟨div_nonneg (sub_nonneg.mpr h1) d.le,(div_le_iff₀ d).mpr (by linarith)⟩

theorem weight_bounds (R : ℝ) (h0 : 0 ≤ R) (h1 : R ≤ 1) :
    (79:ℝ)/125 ≤ weight R ∧ weight R ≤ 1 := by
  have hD : 0 < 1-(46/125)*R := by linarith
  unfold weight
  constructor
  · apply (le_div_iff₀ hD).2
    nlinarith
  · apply (div_le_iff₀ hD).2
    linarith

theorem correction_formula (err oob gamma : ℝ) (h1 : err ≤ oob) (h2 : oob ≤ gamma)
    (hg : err < gamma) :
    adaptiveEstimate err oob gamma - fixedEstimate err oob =
    (oob-err)*((46/125)*(79/125)*relativeOverfit err oob gamma)/
        (1-(46/125)*relativeOverfit err oob gamma) := by
  have hR := rate_bounds err oob gamma h1 h2 hg
  let R := relativeOverfit err oob gamma
  have hD : 0 < 1-(46/125)*R := by dsimp [R]; linarith [hR.2]
  unfold adaptiveEstimate fixedEstimate weight
  change (1-(79/125)/(1-(46/125)*R))*err +
    (79/125)/(1-(46/125)*R)*oob - ((46/125)*err+(79/125)*oob) =
      (oob-err)*((46/125)*(79/125)*R)/(1-(46/125)*R)
  generalize hDdef : 1-(46/125)*R = D at hD ⊢
  field_simp [hD.ne']
  rw [← hDdef]
  ring

theorem interpolation (err oob gamma : ℝ) (h1 : err ≤ oob) (h2 : oob ≤ gamma)
    (hg : err < gamma) :
    fixedEstimate err oob ≤ adaptiveEstimate err oob gamma ∧
      adaptiveEstimate err oob gamma ≤ oob := by
  let R := relativeOverfit err oob gamma
  have hR := rate_bounds err oob gamma h1 h2 hg
  have hw := weight_bounds R hR.1 hR.2
  have A := mul_nonneg (show 0 ≤ weight R-(79:ℝ)/125 by linarith [hw.1]) (sub_nonneg.mpr h1)
  have B := mul_nonneg (show 0 ≤ 1-weight R by linarith [hw.2]) (sub_nonneg.mpr h1)
  unfold adaptiveEstimate fixedEstimate
  change (46/125)*err+(79/125)*oob ≤ (1-weight R)*err+weight R*oob ∧
    (1-weight R)*err+weight R*oob ≤ oob
  exact ⟨by nlinarith,by nlinarith⟩

theorem zero_and_full_overfit_endpoints (err gamma : ℝ) (hg : err < gamma) :
    adaptiveEstimate err err gamma = err ∧ adaptiveEstimate err gamma gamma = gamma := by
  have d : gamma-err ≠ 0 := (sub_pos.mpr hg).ne'
  unfold adaptiveEstimate relativeOverfit weight
  rw [sub_self,zero_div,div_self d]
  norm_num
  ring

#print axioms rate_bounds
#print axioms weight_bounds
#print axioms correction_formula
#print axioms interpolation
#print axioms zero_and_full_overfit_endpoints
end LeanMathProofs.Range1451_1500.N1494

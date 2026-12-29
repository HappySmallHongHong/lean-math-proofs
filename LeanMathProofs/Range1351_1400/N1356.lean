import Mathlib.Tactic
/-! Chao (1984) richness lower-bound estimator and conventional
bias-corrected version as implemented in EstimateS/scikit-bio.
Singleton/doubleton counts f₁,f₂. Algebraic comparison only,
not a guarantee of ecological richness or bias. -/
namespace LeanMathProofs.Range1351_1400.N1356
noncomputable def plain (s f1 f2 : ℝ) := s+f1^2/(2*f2)
noncomputable def corrected (s f1 f2 : ℝ) := s+f1*(f1-1)/(2*(f2+1))

theorem exact_gap {s f1 f2 : ℝ} (hf2 : 0<f2) :
    plain s f1 f2-corrected s f1 f2=f1*(f1+f2)/(2*f2*(f2+1)) := by
  have h₁ : 0<2*f2 := by positivity
  have h₂ : 0<2*(f2+1) := by positivity
  unfold plain corrected
  field_simp
  ring

theorem strict_order {s f1 f2 : ℝ} (hf1 : 0<f1) (hf2 : 0<f2) :
    corrected s f1 f2<plain s f1 f2 := by
  have h := exact_gap (s:=s) (f1:=f1) hf2
  have hp : 0<f1*(f1+f2)/(2*f2*(f2+1)) := by positivity
  linarith

theorem corrected_above_observed {s f1 f2 : ℝ} (hf1 : 1≤f1) (hf2 : 0≤f2) :
    s≤corrected s f1 f2 := by
  have h₁ : 0≤f1 := by linarith
  have h₂ : 0≤f1-1 := by linarith
  have hp : 0≤f1*(f1-1)/(2*(f2+1)) := by positivity
  unfold corrected
  linarith

theorem zero_doubleton (s f1 : ℝ) : corrected s f1 0=s+f1*(f1-1)/2 := by
  unfold corrected; norm_num

theorem witness : plain 5 4 2=9 ∧ corrected 5 4 2=7 ∧ corrected 5 4 0=11 := by
  norm_num [plain,corrected]
#print axioms exact_gap
#print axioms strict_order
#print axioms corrected_above_observed
#print axioms zero_doubleton
#print axioms witness
end LeanMathProofs.Range1351_1400.N1356

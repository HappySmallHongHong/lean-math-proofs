import Mathlib.Tactic
/-! Samejima (1969), graded response model, three categories.
Under logistic cumulative boundaries, x=exp(aθ), u=exp(ab₁),
v=exp(ab₂), 0<u<v, cumulative probabilities x/(x+u), x/(x+v).
The formal rational reparameterization does not estimate ability. -/
namespace LeanMathProofs.Range1351_1400.N1393
noncomputable def above (x u : ℝ) := x/(x+u)
noncomputable def p0 (x u : ℝ) := 1-above x u
noncomputable def p1 (x u v : ℝ) := above x u-above x v
noncomputable def p2 (x v : ℝ) := above x v

theorem normalization (x u v : ℝ) : p0 x u+p1 x u v+p2 x v=1 := by
  unfold p0 p1 p2; ring

theorem middle_formula {x u v : ℝ} (hx : 0<x) (hu : 0<u) (hv : 0<v) :
    p1 x u v=x*(v-u)/((x+u)*(x+v)) := by
  have h₁ : 0<x+u := by positivity
  have h₂ : 0<x+v := by positivity
  unfold p1 above
  field_simp
  ring

theorem probabilities_positive {x u v : ℝ} (hx : 0<x) (hu : 0<u) (huv : u<v) :
    0<p0 x u ∧ 0<p1 x u v ∧ 0<p2 x v := by
  have hv := lt_trans hu huv
  have h₁ : 0<x+u := by positivity
  have h₂ : 0<x+v := by positivity
  have h₃ : 0<v-u := sub_pos.mpr huv
  refine ⟨?_,?_,?_⟩
  · unfold p0 above
    have he : x/(x+u)<1 := (div_lt_iff₀ h₁).2 (by linarith)
    linarith
  · rw [middle_formula hx hu hv]
    positivity
  · unfold p2 above; positivity

theorem middle_peak {x p u v : ℝ} (hx : 0<x) (hp : 0<p) (hu : 0<u) (huv : u<v)
    (he : p^2=u*v) : p1 x u v≤p1 p u v := by
  have hv := lt_trans hu huv
  rw [middle_formula hx hu hv,middle_formula hp hu hv]
  have hd₁ : 0<(x+u)*(x+v) := by positivity
  have hd₂ : 0<(p+u)*(p+v) := by positivity
  apply (div_le_div_iff₀ hd₁ hd₂).2
  have hvu : 0<v-u := sub_pos.mpr huv
  have hpos : 0≤p*(v-u)*(x-p)^2 := by positivity
  have hfactor :
      p*(v-u)*((x+u)*(x+v))-x*(v-u)*((p+u)*(p+v)) =
        p*(v-u)*(x-p)^2 := by
    linear_combination ((x-p)*(v-u))*he
  linarith
theorem witness : p0 2 1=1/3 ∧ p1 2 1 4=1/3 ∧ p2 2 4=1/3 := by
  norm_num [p0,p1,p2,above]
#print axioms normalization
#print axioms middle_formula
#print axioms probabilities_positive
#print axioms middle_peak
#print axioms witness
end LeanMathProofs.Range1351_1400.N1393

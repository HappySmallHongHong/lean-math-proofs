import Mathlib.Tactic
/-! Masters (1982) Rasch partial-credit model for three score levels,
unnormalized probabilities 1,x/a,x²/(ab) with x>0 and thresholds
a,b>0 in exponentiated parameterization. -/
namespace LeanMathProofs.Range1351_1400.N1386
noncomputable def den (x a b : ℝ) := a*b+b*x+x^2
noncomputable def p0 (x a b : ℝ) := a*b/den x a b
noncomputable def p1 (x a b : ℝ) := b*x/den x a b
noncomputable def p2 (x a b : ℝ) := x^2/den x a b
noncomputable def expected (x a b : ℝ) := (b*x+2*x^2)/den x a b

theorem sum_one {x a b : ℝ} (hx : 0<x) (ha : 0<a) (hb : 0<b) :
    p0 x a b+p1 x a b+p2 x a b=1 := by
  have hd : 0<den x a b := by unfold den; positivity
  unfold p0 p1 p2
  field_simp
  unfold den
  ring

theorem adjacent_odds {x a b : ℝ} (hx : 0<x) (ha : 0<a) (hb : 0<b) :
    p1 x a b/p0 x a b=x/a ∧ p2 x a b/p1 x a b=x/b := by
  have hd : 0<den x a b := by unfold den; positivity
  have h₁ : 0<a*b/den x a b := by positivity
  have h₂ : 0<b*x/den x a b := by positivity
  unfold p0 p1 p2
  constructor <;> field_simp <;> ring

theorem increasing_expected {x y a b : ℝ} (hx : 0<x) (hxy : x<y) (ha : 0<a) (hb : 0<b) :
    expected x a b<expected y a b := by
  have hy : 0<y := lt_trans hx hxy
  have h₁ : 0<den x a b := by unfold den; positivity
  have h₂ : 0<den y a b := by unfold den; positivity
  unfold expected
  apply (div_lt_div_iff₀ h₁ h₂).2
  unfold den
  have hp : 0<y-x := sub_pos.mpr hxy
  have h : 0<b*(y-x)*(a*b+2*a*x+2*a*y+x*y) := by positivity
  nlinarith only [h]

theorem witness : p0 1 1 1=1/3 ∧ p1 1 1 1=1/3 ∧ p2 1 1 1=1/3 := by
  norm_num [p0,p1,p2,den]
#print axioms sum_one
#print axioms adjacent_odds
#print axioms increasing_expected
#print axioms witness
end LeanMathProofs.Range1351_1400.N1386

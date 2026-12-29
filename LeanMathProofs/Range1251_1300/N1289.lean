import Mathlib.Tactic
/-! Bureau of Public Roads volume-capacity function, explicitly used
in US Bureau of Transportation Statistics study, fourth-power model.
Use normalized nonnegative traffic intensity x=q/c with positive c.
Total normalized travel cost x t(x); coefficient of its first-order
increment gives the marginal cost formula. -/
namespace LeanMathProofs.Range1251_1300.N1289
noncomputable def travel (t α x : ℝ) := t*(1+α*x^4)
noncomputable def total (t α x : ℝ) := x*travel t α x
noncomputable def marginal (t α x : ℝ) := t*(1+5*α*x^4)

theorem increment (t α x h : ℝ) :
    total t α (x+h)-total t α x-h*marginal t α x =
      t*α*h^2*(10*x^3+10*x^2*h+5*x*h^2+h^3) := by
  unfold total travel marginal
  ring

theorem increment_lower_bound {t α x h : ℝ} (ht : 0≤t) (ha : 0≤α)
    (hx : 0≤x) (hh : 0≤h) :
    h*marginal t α x≤total t α (x+h)-total t α x := by
  have he := increment t α x h
  have hp : 0≤t*α*h^2*(10*x^3+10*x^2*h+5*x*h^2+h^3) := by positivity
  linarith

theorem congestion_gap {t α x : ℝ} (ht : 0<t) (ha : 0<α) (hx : 0<x) :
    marginal t α x-travel t α x=4*t*α*x^4 ∧
    travel t α x<marginal t α x := by
  have h : marginal t α x-travel t α x=4*t*α*x^4 := by
    unfold marginal travel; ring
  refine ⟨h,?_⟩
  have hp : 0<4*t*α*x^4 := by positivity
  linarith

theorem witness : travel 10 (3/20) 1=23/2 ∧ marginal 10 (3/20) 1=35/2 := by
  norm_num [travel,marginal]
#print axioms increment
#print axioms increment_lower_bound
#print axioms congestion_gap
#print axioms witness
end LeanMathProofs.Range1251_1300.N1289

import Mathlib.Tactic
/-! Holt, Forecasting seasonals and trends by exponentially weighted
moving averages (1957; IJForecast reprint 2004), two-component additive
linear trend smoothing. We use the usual level α and trend β
update, real data, parameters in [0,1]. -/
namespace LeanMathProofs.Range1251_1300.N1253
def Valid (α β : ℝ) := 0≤α ∧ α≤1 ∧ 0≤β ∧ β≤1
noncomputable def level (α l b y : ℝ) := α*y+(1-α)*(l+b)
noncomputable def trend (α β l b y : ℝ) :=
  β*(level α l b y-l)+(1-β)*b
noncomputable def forecast (α β l b y h : ℝ) :=
  level α l b y+h*trend α β l b y

theorem error_form (α β l b y h : ℝ) :
    forecast α β l b y h=l+(h+1)*b+α*(1+h*β)*(y-l-b) := by
  unfold forecast trend level; ring

theorem ramp_preserved (α β l b : ℝ) :
    level α l b (l+b)=l+b ∧ trend α β l b (l+b)=b ∧
      ∀ h, forecast α β l b (l+b) h=l+(h+1)*b := by
  refine ⟨?_,?_,?_⟩
  · unfold level; ring
  · unfold trend level; ring
  · intro h; rw [error_form]; ring

theorem response_bound {α β l b y e h : ℝ} (hvalid : Valid α β)
    (he : 0≤e) (hh : 0≤h) :
    0 ≤ forecast α β l b (y+e) h - forecast α β l b y h ∧
      forecast α β l b (y+e) h - forecast α β l b y h≤(1+h)*e := by
  rw [error_form,error_form]
  have heq : l+(h+1)*b+α*(1+h*β)*(y+e-l-b)-
      (l+(h+1)*b+α*(1+h*β)*(y-l-b))=α*(1+h*β)*e := by ring
  rw [heq]
  rcases hvalid with ⟨ha,ha',hb,hb'⟩
  have hp : 0≤1+h*β := by positivity
  constructor
  · positivity
  · apply mul_le_mul_of_nonneg_right _ he
    calc α*(1+h*β) ≤ 1*(1+h*β) := mul_le_mul_of_nonneg_right ha' hp
         _ ≤ 1+h := by nlinarith [mul_nonneg hh (sub_nonneg.mpr hb')]

theorem nontrivial_model : Valid (1/2) (1/2) ∧ forecast (1/2) (1/2) 0 2 4 1=11/2 := by
  norm_num [Valid,forecast,level,trend]
#print axioms error_form
#print axioms ramp_preserved
#print axioms response_bound
#print axioms nontrivial_model
end LeanMathProofs.Range1251_1300.N1253

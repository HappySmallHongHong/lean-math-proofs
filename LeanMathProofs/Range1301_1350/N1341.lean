import Mathlib.Tactic
/-! Willmott, Robeson and Matsuura (2012), A refined index of model
performance, Int J Climatol, piecewise index d_r with c=2.
Here e is nonnegative total absolute error and d>0 observed
total absolute deviation about its mean. -/
namespace LeanMathProofs.Range1301_1350.N1341
noncomputable def score (e d : ℝ) := if e≤2*d then 1-e/(2*d) else 2*d/e-1

theorem range {e d : ℝ} (he : 0≤e) (hd : 0<d) :
    -1<score e d ∧ score e d≤1 := by
  have hp : 0<2*d := by positivity
  unfold score
  split_ifs with h
  · have h₁ : 0≤e/(2*d) := by positivity
    have h₂ : e/(2*d)≤1 := (div_le_iff₀ hp).2 (by linarith)
    constructor <;> linarith
  · have he' : 0<e := by linarith
    have h₁ : 0<2*d/e := by positivity
    have h₂ : 2*d/e<1 := (div_lt_iff₀ he').2 (by linarith)
    constructor <;> linarith

theorem sign {e d : ℝ} (_he : 0≤e) (hd : 0<d) :
    0≤score e d ↔ e≤2*d := by
  have hp : 0<2*d := by positivity
  unfold score
  split_ifs with h
  · have h₂ : e/(2*d)≤1 := (div_le_iff₀ hp).2 (by linarith)
    simp only [h,iff_true]; linarith
  · have he' : 0<e := by linarith
    have h₂ : 2*d/e<1 := (div_lt_iff₀ he').2 (by linarith)
    simp only [h,iff_false]; linarith

theorem strictly_decreasing {e₁ e₂ d : ℝ} (_he : 0≤e₁)
    (h : e₁<e₂) (hd : 0<d) : score e₂ d<score e₁ d := by
  have hp : 0<2*d := by positivity
  unfold score
  split_ifs with h₂ h₁ h₁
  · have hh := (div_lt_div_iff_of_pos_right hp).2 h; linarith
  · linarith
  · have ha : 0<e₂ := by linarith
    have hh : 2*d/e₂<1 := (div_lt_iff₀ ha).2 (by linarith)
    have hh' : e₁/(2*d)≤1 := (div_le_iff₀ hp).2 (by linarith)
    linarith
  · have ha : 0<e₁ := by linarith
    have hb : 0<e₂ := by linarith
    have hh : 2*d/e₂<2*d/e₁ :=
      (div_lt_div_iff₀ hb ha).2 (mul_lt_mul_of_pos_left h hp)
    linarith

theorem witness : score 0 1=1 ∧ score 2 1=0 ∧ score 4 1= -1/2 := by norm_num [score]
#print axioms range
#print axioms sign
#print axioms strictly_decreasing
#print axioms witness
end LeanMathProofs.Range1301_1350.N1341

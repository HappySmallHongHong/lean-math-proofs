import Mathlib.Tactic
/-! Holling II and III responses, exact two rational formulas in
"Holling meets habitat selection", Movement Ecology 9 (2021),
section Referencing Holling’s types (doi:10.1186/s40462-021-00282-6).
The mathematical statement uses positive scale a, half-saturation b,
and nonnegative availability x. No ecological empirical claim. -/
namespace LeanMathProofs.Range1251_1300.N1252
noncomputable def responseII (a b x : ℝ) := a*x/(b+x)
noncomputable def responseIII (a b x : ℝ) := a*x^2/(b^2+x^2)

theorem comparison {a b x : ℝ} (ha : 0<a) (hb : 0<b) (hx : 0<x) :
    responseIII a b x < responseII a b x ↔ x<b := by
  have hp : 0<b+x := by positivity
  have hq : 0<b^2+x^2 := by positivity
  unfold responseIII responseII
  rw [div_lt_div_iff₀ hq hp]
  have hfac : a*x*b>0 := by positivity
  constructor
  · intro h
    have hh : a*x*b*(x-b)<0 := by nlinarith only [h]
    by_contra! hn
    exact (not_lt_of_ge (mul_nonneg hfac.le (sub_nonneg.mpr hn))) hh
  · intro h
    have hh := mul_neg_of_pos_of_neg hfac (sub_neg.mpr h)
    nlinarith only [hh]

theorem overrepresentation {a b x : ℝ} (hb : 0<b) (hx : 0<x) :
    x < responseIII a b x ↔ (x-a/2)^2 < (a/2)^2-b^2 := by
  have hq : 0<b^2+x^2 := by positivity
  unfold responseIII
  rw [lt_div_iff₀ hq]
  constructor
  · intro h
    have hh : x*(x^2-a*x+b^2)<0 := by nlinarith only [h]
    have ht : x^2-a*x+b^2<0 := by
      by_contra! hn
      exact (not_lt_of_ge (mul_nonneg hx.le hn)) hh
    nlinarith only [ht]
  · intro h
    have ht : x^2-a*x+b^2<0 := by nlinarith only [h]
    have hh := mul_neg_of_pos_of_neg hx ht
    nlinarith only [hh]

theorem half_saturation {a b : ℝ} (hb : 0<b) :
    responseIII a b b=a/2 ∧ responseII a b b=a/2 := by
  have h₁ : b≠0 := ne_of_gt hb
  have h₂ : b^2+b^2≠0 := ne_of_gt (by positivity)
  have h₃ : b+b≠0 := ne_of_gt (by positivity)
  constructor <;> simp only [responseIII,responseII] <;> field_simp <;> ring

theorem witness :
    responseIII 4 1 (1/2) < responseII 4 1 (1/2) ∧
    responseIII 4 1 2 > responseII 4 1 2 :=
  by norm_num [responseIII,responseII]
#print axioms comparison
#print axioms overrepresentation
#print axioms half_saturation
#print axioms witness
end LeanMathProofs.Range1251_1300.N1252

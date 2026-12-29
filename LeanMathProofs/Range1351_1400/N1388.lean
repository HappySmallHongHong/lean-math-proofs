import Mathlib.Tactic
/-! McDonald (1999) coefficient omega in one-factor congeneric model
with uncorrelated residuals, factor variance one. Two indicators,
loadings a,b and nonnegative residual variances e₁,e₂. -/
namespace LeanMathProofs.Range1351_1400.N1388
noncomputable def variance (a b e₁ e₂ : ℝ) := (a+b)^2+e₁+e₂
noncomputable def omega (a b e₁ e₂ : ℝ) := (a+b)^2/variance a b e₁ e₂
noncomputable def alpha (a b e₁ e₂ : ℝ) := 4*a*b/variance a b e₁ e₂

theorem discrepancy {a b e₁ e₂ : ℝ} (h : 0<variance a b e₁ e₂) :
    omega a b e₁ e₂-alpha a b e₁ e₂=(a-b)^2/variance a b e₁ e₂ := by
  unfold omega alpha
  field_simp
  ring

theorem reliability_order {a b e₁ e₂ : ℝ} (h : 0<variance a b e₁ e₂) :
    alpha a b e₁ e₂≤omega a b e₁ e₂ := by
  have hp : 0≤(a-b)^2/variance a b e₁ e₂ := by positivity
  have he := discrepancy h
  linarith

theorem equality_iff {a b e₁ e₂ : ℝ} (h : 0<variance a b e₁ e₂) :
    omega a b e₁ e₂=alpha a b e₁ e₂ ↔ a=b := by
  have he := discrepancy h
  constructor
  · intro h'
    rw [h',sub_self] at he
    have hz := (div_eq_zero_iff.mp he.symm).resolve_right h.ne'
    nlinarith
  · rintro rfl
    rw [sub_self,zero_pow (by decide : (2:ℕ)≠0),zero_div] at he
    linarith

theorem range {a b e₁ e₂ : ℝ} (ha : 0≤a) (hb : 0≤b) (he₁ : 0≤e₁) (he₂ : 0≤e₂)
    (h : 0<variance a b e₁ e₂) :
    0≤alpha a b e₁ e₂ ∧ omega a b e₁ e₂≤1 := by
  constructor
  · unfold alpha; positivity
  · unfold omega
    apply (div_le_iff₀ h).2
    unfold variance
    linarith

theorem witness : alpha 1 2 1 1=8/11 ∧ omega 1 2 1 1=9/11 := by norm_num [alpha,omega,variance]
#print axioms discrepancy
#print axioms reliability_order
#print axioms equality_iff
#print axioms range
#print axioms witness
end LeanMathProofs.Range1351_1400.N1388

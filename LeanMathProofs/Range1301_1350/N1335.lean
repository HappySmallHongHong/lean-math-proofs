import Mathlib.Tactic
/-! Nagelkerke (1991), Biometrika 78, 691–692. Write p=L0^(2/n),
q=L1^(2/n). For discrete likelihoods 0<p≤q≤1 and p<1, the
max-rescaled likelihood index is [1-p/q]/[1-p]. -/
namespace LeanMathProofs.Range1301_1350.N1335
noncomputable def coxSnell (p q : ℝ) := 1-p/q
noncomputable def rescaled (p q : ℝ) := coxSnell p q/(1-p)

theorem exact_gap {p q : ℝ} (hp : 0<p) (hp' : p<1) (hq : p≤q) :
    1-rescaled p q=p*(1-q)/(q*(1-p)) := by
  have hq' : 0<q := lt_of_lt_of_le hp hq
  have hden : 0<1-p := by linarith
  unfold rescaled coxSnell
  field_simp
  ring

theorem range {p q : ℝ} (hp : 0<p) (hp' : p<1) (hq : p≤q) (hq' : q≤1) :
    0≤rescaled p q ∧ rescaled p q≤1 := by
  have hq₀ : 0<q := lt_of_lt_of_le hp hq
  have hden : 0<1-p := by linarith
  have h₁ : p/q≤1 := (div_le_iff₀ hq₀).2 (by linarith)
  have h₂ : 0≤p*(1-q)/(q*(1-p)) := by
    have : 0≤1-q := by linarith
    positivity
  have h := exact_gap hp hp' hq
  constructor
  · unfold rescaled coxSnell
    exact div_nonneg (by linarith) hden.le
  · linarith

theorem strictly_increasing {p q₁ q₂ : ℝ} (hp : 0<p) (hp' : p<1)
    (hq : p≤q₁) (hq' : q₁<q₂) : rescaled p q₁<rescaled p q₂ := by
  have h₁ : 0<q₁ := lt_of_lt_of_le hp hq
  have h₂ : 0<q₂ := lt_trans h₁ hq'
  have hden : 0<1-p := by linarith
  have hh : p/q₂<p/q₁ := (div_lt_div_iff₀ h₂ h₁).2 (mul_lt_mul_of_pos_left hq' hp)
  unfold rescaled coxSnell
  exact (div_lt_div_iff_of_pos_right hden).2 (by linarith)

theorem witness : rescaled (1/2) (1/2)=0 ∧ rescaled (1/2) 1=1 ∧
    rescaled (1/2) (3/4)=2/3 := by norm_num [rescaled,coxSnell]
#print axioms exact_gap
#print axioms range
#print axioms strictly_increasing
#print axioms witness
end LeanMathProofs.Range1301_1350.N1335

import Mathlib.Tactic
/-! Hassell 1975, Density-dependence in single-species populations,
Eq.(11) and Eq.(15). Exponent b=2 and growth factor s² with s>0,
continuous nonnegative population. Deterministic equilibrium only. -/
namespace LeanMathProofs.Range1301_1350.N1323
noncomputable def next (a s x : ℝ) := s^2*x/(1+a*x)^2
noncomputable def equilibrium (a s : ℝ) := (s-1)/a

theorem difference {a s x : ℝ} (ha : 0<a) (hx : 0<x) :
    next a s x-x=x*(s-(1+a*x))*(s+(1+a*x))/(1+a*x)^2 := by
  have h : 0<1+a*x := by positivity
  unfold next
  field_simp
  ring

theorem grows_iff {a s x : ℝ} (ha : 0<a) (hs : 0<s) (hx : 0<x) :
    x<next a s x ↔ x<equilibrium a s := by
  have h : 0<(1+a*x)^2 := by positivity
  have hsum : 0<s+(1+a*x) := by positivity
  unfold next equilibrium
  rw [lt_div_iff₀ h, lt_div_iff₀ ha]
  constructor
  · intro h'
    have hh : x*(s-(1+a*x))*(s+(1+a*x))>0 := by nlinarith only [h']
    by_contra! hn
    have hn' : s-(1+a*x)≤0 := by linarith
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hx.le hn') hsum.le)) hh
  · intro h'
    have hh : 0<s-(1+a*x) := by linarith
    nlinarith only [mul_pos (mul_pos hx hh) hsum]

theorem positive_fixed_iff {a s x : ℝ} (ha : 0<a) (hs : 0<s) (hx : 0<x) :
    next a s x=x ↔ x=equilibrium a s := by
  have ht : 0<1+a*x := by positivity
  have hsq : 0<(1+a*x)^2 := by positivity
  unfold next equilibrium
  rw [div_eq_iff (ne_of_gt hsq),eq_div_iff (ne_of_gt ha)]
  constructor
  · intro h
    have hprod : x*(s-(1+a*x))*(s+(1+a*x))=0 := by nlinarith only [h]
    rcases mul_eq_zero.mp hprod with h₁|h₂
    · rcases mul_eq_zero.mp h₁ with h₃|h₄
      · exact (hx.ne' h₃).elim
      · linarith
    · linarith
  · intro h
    have he : s=1+a*x := by linarith
    rw [he]; ring

theorem witness : next 2 3 1=1 ∧ next 2 3 (1/2)>1/2 := by norm_num [next]
#print axioms difference
#print axioms grows_iff
#print axioms positive_fixed_iff
#print axioms witness
end LeanMathProofs.Range1301_1350.N1323

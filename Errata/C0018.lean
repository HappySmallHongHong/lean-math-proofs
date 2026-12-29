import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic

namespace LeanMathProofs.Corrections.C0018

/-- A circle centered at (u,v), radius r>0, tangent to the positive x-axis,
passes through (0,a) and (0,b). The positive tangency point forces u>0. -/
def Fits (a b u v r : ℝ) : Prop :=
  0<u ∧ 0<r ∧ r=|v| ∧ u^2+(v-a)^2=r^2 ∧ u^2+(v-b)^2=r^2

theorem corrected (a b u v r : ℝ) (hne : a≠b) (h : Fits a b u v r) :
    v=(a+b)/2 ∧ r=|a+b|/2 ∧ u^2=a*b := by
  rcases h with ⟨_,_,ht,ha,hb⟩
  have hz : (a-b)*(a+b-2*v)=0 := by nlinarith
  have hv : v=(a+b)/2 := by
    have hh := (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hne)
    linarith
  have hr : r=|a+b|/2 := by rw [ht,hv,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have hsq : r^2=v^2 := by rw [ht,sq_abs]
  refine ⟨hv,hr,?_⟩
  have hv2 : 2*v=a+b := by linarith
  linear_combination ha+hsq+a*hv2

theorem corrected_iff (a b u v r : ℝ) (hne : a≠b) :
    Fits a b u v r ↔ 0<u ∧ 0<r ∧ v=(a+b)/2 ∧ r=|a+b|/2 ∧ u^2=a*b := by
  constructor
  · intro h
    exact ⟨h.1,h.2.1,corrected a b u v r hne h⟩
  · rintro ⟨hu,hr,hv,hr',hsq⟩
    have ht : r=|v| := by rw [hv,hr',abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    have hv2 : 2*v=a+b := by linarith
    have hr2 : r^2=v^2 := by rw [ht,sq_abs]
    refine ⟨hu,hr,ht,?_,?_⟩
    · linear_combination hsq-hr2-a*hv2
    · linear_combination hsq-hr2-b*hv2

theorem exists_corrected (a b : ℝ) (hab : 0<a*b) (hne : a≠b) :
    Fits a b (Real.sqrt (a*b)) ((a+b)/2) (|a+b|/2) := by
  apply (corrected_iff a b _ _ _ hne).mpr
  have hsum : a+b≠0 := by
    intro h
    have ha : a*b = -a^2 := by linear_combination a*h
    nlinarith
  refine ⟨Real.sqrt_pos.2 hab,div_pos (abs_pos.mpr hsum) (by norm_num),rfl,rfl,
    Real.sq_sqrt (le_of_lt hab)⟩

theorem negative_counterexample :
    Fits (-1) (-9) 3 (-5) 5 ∧ (5:ℝ) ≠ ((-1)+(-9))/2 := by
  norm_num [Fits,abs_of_nonneg (show 0≤(5/2:ℝ) by norm_num)]

theorem coincident_counterexample :
    Fits 1 1 1 1 1 ∧ Fits 1 1 2 (5/2) (5/2) ∧ (1:ℝ)≠5/2 := by
  norm_num [Fits,abs_of_nonneg (show 0≤(5/2:ℝ) by norm_num)]

#print axioms corrected
#print axioms corrected_iff
#print axioms exists_corrected
#print axioms negative_counterexample
#print axioms coincident_counterexample
end LeanMathProofs.Corrections.C0018

import Mathlib.Data.Real.Basic
import Mathlib.Tactic
namespace LeanMathProofs.Range0551_0600.N0571
noncomputable def h (a b c x : ℝ) := (a*x+b)/(b*x+c)
/-- The involution criterion includes both domain exclusions in the question. -/
theorem solution (a b c : ℝ) (_ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
  (∀ x, x ≠ -c/b → h a b c x ≠ -c/b → h a b c (h a b c x) = x) ↔ c = -a := by
  constructor
  · intro H
    have h0 : (0:ℝ) ≠ -c/b := by
      intro hh
      have hh' := (eq_div_iff hb).mp hh
      simp at hh'
      exact hc hh'
    have h1 : h a b c 0 ≠ -c/b := by
      simp only [h,mul_zero,zero_add]
      intro hh
      have hh' := (div_eq_div_iff hc hb).mp hh
      nlinarith [sq_pos_of_ne_zero hb, sq_pos_of_ne_zero hc]
    have he := H 0 h0 h1
    have hn : a*h a b c 0+b=0 := (div_eq_zero_iff.mp he).resolve_right (by
      intro hz
      apply h1
      apply (eq_div_iff hb).mpr
      nlinarith)
    simp [h] at hn
    field_simp [hc] at hn
    have hm : b*(a+c)=0 := by nlinarith
    rcases mul_eq_zero.mp hm with hz|hz
    · contradiction
    · linarith
  · intro hc'
    subst c
    intro x hx hy
    have d1 : b*x + -a ≠ 0 := by
      intro hz
      apply hx
      apply (eq_div_iff hb).mpr
      nlinarith
    have d2 : b*h a b (-a) x + -a ≠ 0 := by
      intro hz
      apply hy
      apply (eq_div_iff hb).mpr
      nlinarith
    unfold h at d2 ⊢
    apply (div_eq_iff d2).mpr
    field_simp [d1]
    ring
#print axioms solution
end LeanMathProofs.Range0551_0600.N0571

import Mathlib.Tactic
/-! CMS COMC 2012 C1, official pp.17–18.
https://cms.math.ca/wp-content/uploads/2024/06/comc2012-official-solutions-en.pdf#page=17 -/
namespace LeanMathProofs.Range1051_1100.N1053
noncomputable def f (x:ℝ) := x^2
noncomputable def g (x:ℝ) := 3*x-8
noncomputable def h (r x:ℝ) := 3*x-r
theorem part_a : f 2=4 ∧ g (f 2)=4 := by norm_num [f,g]
theorem part_b (x:ℝ) : f (g x)=g (f x) ↔ x=2 ∨ x=6 := by
  unfold f g
  constructor
  · intro he
    have hprod:(x-2)*(x-6)=0 := by nlinarith
    rcases mul_eq_zero.mp hprod with hh|hh
    · left; linarith
    · right; linarith
  · rintro (rfl|rfl) <;> norm_num
theorem part_c (r:ℝ) : f (h r 2)=h r (f 2) ↔ r=3 ∨ r=8 := by
  unfold f h
  constructor
  · intro he
    have hprod:(r-3)*(r-8)=0 := by nlinarith
    rcases mul_eq_zero.mp hprod with hh|hh
    · left; linarith
    · right; linarith
  · rintro (rfl|rfl) <;> norm_num
#print axioms part_a
#print axioms part_b
#print axioms part_c
end LeanMathProofs.Range1051_1100.N1053

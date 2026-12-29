import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Tactic
/-! CMS COMC 2024 C1, official pp.12–13.
https://cms.math.ca/wp-content/uploads/2025/01/COMC2024-official-solutions.pdf#page=13
All parts (a–d), rational and trigonometric symmetric functions. -/
namespace LeanMathProofs.Range0951_1000.N0991
noncomputable section
def f (x y t : ℝ) := (x^2-y^2)/2-(x-y*t)^2/(1-t^2)
def g (x y s : ℝ) := (x^2-y^2)*(1+Real.sin s)/2-(x-y*Real.sin s)^2/(1-Real.sin s)
theorem part_a : f 2 0 3=5/2 ∧ f 0 2 3=5/2 := by norm_num [f]
theorem part_b (x y : ℝ) : f x y 0=f y x 0 := by unfold f; ring
theorem part_c (x y t : ℝ) (h1 : t≠1) (h2 : t≠ -1) : f x y t=f y x t := by
  have h : 1-t^2≠0 := by
    intro he
    have hh : (t-1)*(t+1)=0 := by nlinarith
    rcases mul_eq_zero.mp hh with h|h
    · exact h1 (by linarith)
    · exact h2 (by linarith)
  unfold f
  field_simp
  ring
theorem part_d (x y s : ℝ) (h : Real.sin s≠1) : g x y s=g y x s := by
  have h' : 1-Real.sin s≠0 := sub_ne_zero.mpr (Ne.symm h)
  unfold g
  field_simp
  ring
theorem part_d_original (x y s : ℝ) (h : ∀ k : ℤ, s≠Real.pi/2+(k:ℝ)*(2*Real.pi)) : g x y s=g y x s := by
  apply part_d
  intro hh
  obtain ⟨k,hk⟩ := Real.sin_eq_one_iff.mp hh
  exact h k hk.symm
end
#print axioms part_d_original
#print axioms part_a
#print axioms part_b
#print axioms part_c
#print axioms part_d
end LeanMathProofs.Range0951_1000.N0991

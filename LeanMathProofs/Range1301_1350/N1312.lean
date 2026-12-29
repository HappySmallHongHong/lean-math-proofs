import Mathlib.Tactic

namespace LeanMathProofs.Range1301_1350.N1312
/-! UKMT Hamilton2021 question 4. Rectangle area 6; opposite similar corner rectangles have combined area 4. In diagonal coordinates with fractional split t, areas are 6t² and 6(1−t)².
Primary source: https://ukmt.org.uk/wp-content/uploads/2023/08/Hamilton-2021-paper.pdf#page=3 -/
theorem classify (t : ℝ) (_ht : 0<t) (_ht' : t<1)
    (h : 6*t^2 + 6*(1-t)^2 = 4) :
    t=(3-Real.sqrt 3)/6 ∨ t=(3+Real.sqrt 3)/6 := by
  have hs : (Real.sqrt 3)^2=3 := Real.sq_sqrt (by norm_num)
  have hf : (6*t-3-Real.sqrt 3)*(6*t-3+Real.sqrt 3)=0 := by
    nlinarith only [h,hs]
  rcases mul_eq_zero.mp hf with hf|hf <;> [right; left] <;> linarith
theorem area (t : ℝ) : 0<t ∧ t<1 ∧ 6*t^2+6*(1-t)^2=4 →
    6*t^2 = 2-Real.sqrt 3 ∨ 6*t^2=2+Real.sqrt 3 := by
  rintro ⟨ht,ht',h⟩
  have hz := classify t ht ht' h
  have hs : (Real.sqrt 3)^2=3 := Real.sq_sqrt (by norm_num)
  rcases hz with hz|hz
  · left; rw [hz]; nlinarith only [hs]
  · right; rw [hz]; nlinarith only [hs]
theorem attained : ∀ a : ℝ, (a=2-Real.sqrt 3 ∨ a=2+Real.sqrt 3) →
    ∃ t : ℝ, 0<t ∧ t<1 ∧ 6*t^2+6*(1-t)^2=4 ∧ a=6*t^2 := by
  intro a ha
  have hs : (Real.sqrt 3)^2=3 := Real.sq_sqrt (by norm_num)
  have hn : 0≤Real.sqrt 3 := Real.sqrt_nonneg _
  have hl : Real.sqrt 3<3 := by nlinarith
  rcases ha with ha|ha
  · refine ⟨(3-Real.sqrt 3)/6, by linarith, by linarith, ?_, ?_⟩
    · nlinarith only [hs]
    · rw [ha]; nlinarith only [hs]
  · refine ⟨(3+Real.sqrt 3)/6, by linarith, by linarith, ?_, ?_⟩
    · nlinarith only [hs]
    · rw [ha]; nlinarith only [hs]
#print axioms classify
#print axioms area
#print axioms attained
end LeanMathProofs.Range1301_1350.N1312

import Mathlib.Tactic
/-! CMS COMC 2006 A4, exam p.2.
https://cms.math.ca/wp-content/uploads/2024/06/comc2006-exam-en.pdf#page=2
All real solutions of the reciprocal system, with nonzero denominators. -/
namespace LeanMathProofs.Range1101_1150.N1108
theorem classification (x y:ℝ) (hx:x≠0) (hy:y≠0) :
    (4/x+5/y^2=12 ∧ 3/x+7/y^2=22) ↔
    x= -1/2 ∧ (y=1/2 ∨ y= -1/2) := by
  constructor
  · rintro ⟨h1,h2⟩
    have hX : 1/x= -2 := by
      have he : 4/x=4*(1/x) := by ring
      have hf : 3/x=3*(1/x) := by ring
      have hg : 5/y^2=5*(1/y^2) := by ring
      have hh : 7/y^2=7*(1/y^2) := by ring
      rw [he,hg] at h1
      rw [hf,hh] at h2
      linarith
    have hY : 1/y^2=4 := by
      have he : 4/x=4*(1/x) := by ring
      have hg : 5/y^2=5*(1/y^2) := by ring
      rw [he,hg,hX] at h1
      linarith
    have xx : x= -1/2 := by field_simp at hX; linarith
    have yy : (y-1/2)*(y+1/2)=0 := by field_simp at hY; nlinarith
    refine ⟨xx,?_⟩
    rcases mul_eq_zero.mp yy with h|h
    · left; linarith
    · right; linarith
  · rintro ⟨rfl,rfl|rfl⟩ <;> norm_num
#print axioms classification
end LeanMathProofs.Range1101_1150.N1108

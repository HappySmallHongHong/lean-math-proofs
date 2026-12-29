import Mathlib.Tactic
/-! CMS COMC 2007 B1, exam p.3.
https://cms.math.ca/wp-content/uploads/2024/06/comc2007-exam-en.pdf#page=3
All four subparts: actual arithmetic and geometric sequences, middle and sixth terms. -/
namespace LeanMathProofs.Range1101_1150.N1113
theorem part_a (x:ℝ) : (2*x+2-(x-1)=7*x+1-(2*x+2)) ↔ x=1 := by
  constructor <;> intro h <;> linarith
noncomputable def arith (x:ℝ) (n:ℕ) : ℝ := (x-1)+n*(x+3)
theorem part_b (x:ℝ) (hx:x=1) (n:ℕ) (h:arith x n=72) :
    n=18 ∧ arith x (n/2)=36 := by
  subst x
  norm_num [arith] at h ⊢
  have he : (n:ℝ)=18 := by linarith
  have hn : n=18 := by exact_mod_cast he
  subst n
  norm_num
theorem part_c (y:ℝ) :
    (∃ r:ℝ,(y-1)*r=2*y+2 ∧ (y-1)*r^2=7*y+1) ↔ y=5 ∨ y= -1/3 := by
  constructor
  · rintro ⟨r,h1,h2⟩
    have h : (2*y+2)^2=(y-1)*(7*y+1) := by rw [←h1,←h2]; ring
    have hh : (y-5)*(3*y+1)=0 := by nlinarith
    rcases mul_eq_zero.mp hh with h|h
    · left; linarith
    · right; linarith
  · rintro (rfl|rfl)
    · exact ⟨3,by norm_num,by norm_num⟩
    · exact ⟨-1,by norm_num,by norm_num⟩
theorem part_d (y r:ℝ) (h1:(y-1)*r=2*y+2) (h2:(y-1)*r^2=7*y+1) :
    (y=5 ∧ (y-1)*r^5=972) ∨ (y= -1/3 ∧ (y-1)*r^5=4/3) := by
  rcases (part_c y).mp ⟨r,h1,h2⟩ with h|h
  · left
    subst y
    have hr:r=3 := by linarith
    subst r
    norm_num
  · right
    subst y
    have hr:r= -1 := by linarith
    subst r
    norm_num
#print axioms part_a
#print axioms part_b
#print axioms part_c
#print axioms part_d
end LeanMathProofs.Range1101_1150.N1113

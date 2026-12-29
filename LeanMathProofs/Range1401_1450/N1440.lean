import Mathlib

open scoped BigOperators

noncomputable section

namespace LeanMathProofs.Range1401_1450.N1440

def energy (a b : ℝ) := a^2+(a+b)^2+b^2+2*(a^2+b^2)
def left (a b : ℝ) := (energy a b-4*b^2)/energy a b
def right (a b : ℝ) := (energy a b-4*a^2)/energy a b
def center (a b : ℝ) := energy a b / energy a b

 theorem center_and_ends (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : left a b < center a b ∧ right a b < center a b ∧ (left a b < right a b ↔ a < b) := by
  have he : 0 < energy a b := by unfold energy; nlinarith [sq_pos_of_pos ha, sq_nonneg (a+b), sq_nonneg b]
  unfold left right center
  constructor
  · apply div_lt_div_of_pos_right _ he
    nlinarith [sq_pos_of_pos hb]
  constructor
  · apply div_lt_div_of_pos_right _ he
    nlinarith [sq_pos_of_pos ha]
  rw [div_lt_div_iff_of_pos_right he]
  constructor <;> intro h
  · by_contra! h'
    nlinarith [mul_nonneg (sub_nonneg.mpr h') (add_nonneg (le_of_lt ha) (le_of_lt hb))]
  · nlinarith [mul_pos (sub_pos.mpr h) (add_pos ha hb)]

 theorem asymmetric_model : left 1 2 < right 1 2 ∧ right 1 2 < center 1 2 := by
  norm_num [left,right,center,energy]

#print axioms center_and_ends
#print axioms asymmetric_model

end LeanMathProofs.Range1401_1450.N1440

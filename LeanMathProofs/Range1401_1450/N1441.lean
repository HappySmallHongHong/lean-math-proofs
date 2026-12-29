import Mathlib

open scoped BigOperators

noncomputable section

namespace LeanMathProofs.Range1401_1450.N1441

def psi (x : ℝ) := if |x| ≤ 1 then x*(1-x^2)^2 else 0

 theorem redescending_and_sign (x : ℝ) : (1 ≤ |x| → psi x=0) ∧ (0 < x → x < 1 → 0 < psi x) ∧ psi (-x) = -psi x := by
  constructor
  · intro h
    unfold psi
    split_ifs with hx
    · have ht : |x|=1 := le_antisymm hx h
      have hs : x^2=1 := by rw [← sq_abs x, ht]; norm_num
      simp [hs]
    · rfl
  constructor
  · intro hx hx1
    unfold psi
    rw [if_pos (by rw [abs_of_pos hx]; exact le_of_lt hx1)]
    have hh : 0 < 1-x^2 := by nlinarith [mul_pos hx (sub_pos.mpr hx1)]
    positivity
  · unfold psi
    rw [abs_neg]
    split_ifs <;> ring

 theorem interior_and_outlier : psi (1/2)=9/32 ∧ psi 2=0 ∧ psi (-1/2)= -9/32 := by
  norm_num [psi, abs_of_nonneg, abs_of_nonpos]

#print axioms redescending_and_sign
#print axioms interior_and_outlier

end LeanMathProofs.Range1401_1450.N1441

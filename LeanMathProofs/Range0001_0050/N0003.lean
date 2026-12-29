import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

noncomputable section

/-! Austrian Mathematical Olympiad 2024, Junior Regional Competition, problem 1.
Proposed by Karl Czakler.
Source: https://oemo.at/OeMO/Downloads/datei/1186/download
-/

namespace LeanMathProofs.Range0001_0050.N0003

theorem solution (x y : ℝ) (hx : 0 < x) (hy : 0 < y)
    (h : x+y=1) :
    6 ≤ (x+1)/y+(y+1)/x ∧
      ((x+1)/y+(y+1)/x=6 ↔ x=1/2 ∧ y=1/2) := by
  have hp := mul_pos hx hy
  have hid : (((x+1)/y+(y+1)/x)-6)*(x*y)=2*(x-y)^2 := by
    calc
      _ = (x+1)*x+(y+1)*y-6*x*y := by
        field_simp [ne_of_gt hx, ne_of_gt hy]
        ring
      _ = _ := by linear_combination -(x+y)*h
  constructor
  · by_contra! hbad
    have hneg := mul_neg_of_neg_of_pos
      (show ((x+1)/y+(y+1)/x)-6<0 by linarith) hp
    rw [hid] at hneg
    nlinarith [sq_nonneg (x-y)]
  · constructor
    · intro heq
      rw [heq, sub_self, zero_mul] at hid
      have hz : (x-y)^2=0 := by linarith
      have hz' : x-y=0 := pow_eq_zero hz
      constructor <;> linarith
    · rintro ⟨rfl,rfl⟩
      norm_num

#print axioms solution

end LeanMathProofs.Range0001_0050.N0003

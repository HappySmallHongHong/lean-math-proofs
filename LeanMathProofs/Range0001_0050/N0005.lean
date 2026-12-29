import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

noncomputable section

/-!
# Austrian Mathematical Olympiad 2026, Regional Competition, problem 1
Proposed by Karl Czakler.
Source: https://www.oemo.at/OeMO/Downloads/datei/1457/download
We prove the lower bound and the exact equality condition.
-/

namespace LeanMathProofs.Range0001_0050.N0005

theorem solution (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (h : (a + 4) * (b + 1) = 24) :
    13 ≤ a ^ 2 + b ^ 2 ∧
      (a ^ 2 + b ^ 2 = 13 ↔ a = 2 ∧ b = 3) := by
  have hIdentity : (4 * a + 6 * b - 26) * (a + 4) = 4 * (a - 2)^2 := by
    linear_combination 6 * h
  have hLin : 0 ≤ 4 * a + 6 * b - 26 := by
    by_contra! hn
    have hneg := mul_neg_of_neg_of_pos hn (show 0 < a + 4 by linarith)
    rw [hIdentity] at hneg
    nlinarith [sq_nonneg (a - 2)]
  have hA := sq_nonneg (a - 2)
  have hB := sq_nonneg (b - 3)
  constructor
  · nlinarith
  · constructor
    · intro heq
      have ha2 : (a - 2)^2 = 0 := by nlinarith
      have hb2 : (b - 3)^2 = 0 := by nlinarith
      constructor
      · have hz : a-2=0 := pow_eq_zero ha2
        linarith
      · have hz : b-3=0 := pow_eq_zero hb2
        linarith
    · rintro ⟨rfl, rfl⟩
      norm_num

theorem sharp : ∃ a b : ℝ, 0 < a ∧ 0 < b ∧
    (a + 4) * (b + 1) = 24 ∧ a^2 + b^2 = 13 := by
  exact ⟨2, 3, by norm_num, by norm_num, by norm_num, by norm_num⟩

#print axioms solution
#print axioms sharp

end LeanMathProofs.Range0001_0050.N0005

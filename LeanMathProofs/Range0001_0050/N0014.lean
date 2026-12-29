import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Euclid 2026, Q5(b): a square between a parabola and the x-axis

Source: https://cemc.uwaterloo.ca/sites/default/files/documents/2026/2026EuclidContest.html

Coordinate model: the top vertices are (a,0) and (b,0); the bottom
vertices are (b,-h) and (a,-h). A positive h and the equality between
the squared horizontal and vertical lengths give precisely a square
with the top side on the x-axis. The last two conditions put the two
bottom vertices on the specified parabola. The area is h².
-/
namespace LeanMathProofs.Range0001_0050.N0014

def SquareConfig (a b h : ℝ) : Prop :=
  0 < h ∧ a ≠ b ∧ (b - a)^2 = h^2 ∧ -h = a^2 - 4 ∧ -h = b^2 - 4

theorem square_area (a b h : ℝ) (cfg : SquareConfig a b h) :
    h^2 = 24 - 8 * Real.sqrt 5 := by
  rcases cfg with ⟨hh, hab, hlength, ha, hb⟩
  have hfac : (a - b) * (a + b) = 0 := by linear_combination hb - ha
  have hne : a - b ≠ 0 := sub_ne_zero.mpr hab
  have hsum : a + b = 0 := (mul_eq_zero.mp hfac).resolve_left hne
  have hb' : b = -a := by linarith
  rw [hb'] at hlength
  have hsideSq : h^2 + 4*h - 16 = 0 := by nlinarith [hlength, ha]
  have hs : (Real.sqrt 5)^2 = (5 : ℝ) := Real.sq_sqrt (by norm_num)
  have hsn : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg _
  have hf : (h + 2 - 2 * Real.sqrt 5) * (h + 2 + 2 * Real.sqrt 5) = 0 := by
    nlinarith [hsideSq, hs]
  have hpositive : 0 < h + 2 + 2 * Real.sqrt 5 := by linarith
  have heq := (mul_eq_zero.mp hf).resolve_right (ne_of_gt hpositive)
  have hval : h = 2 * Real.sqrt 5 - 2 := by linarith
  linarith [hsideSq, hval]

theorem square_exists : ∃ a b h : ℝ, SquareConfig a b h := by
  have hs : (Real.sqrt 5)^2 = (5 : ℝ) := Real.sq_sqrt (by norm_num)
  have hsn : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg _
  have hs1 : 1 < Real.sqrt 5 := by
    by_contra! h
    have hprod : 0 ≤ (1 - Real.sqrt 5) * (1 + Real.sqrt 5) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith
  refine ⟨1 - Real.sqrt 5, Real.sqrt 5 - 1, 2 * Real.sqrt 5 - 2, ?_⟩
  unfold SquareConfig
  refine ⟨by linarith, by linarith, by ring, ?_, ?_⟩ <;> nlinarith

-- The answer in the exact form requested by the contest.
theorem square_area_radical (a b h : ℝ) (cfg : SquareConfig a b h) :
    h^2 = 24 - Real.sqrt 320 := by
  rw [square_area a b h cfg]
  have hs : (Real.sqrt 5)^2 = (5 : ℝ) := Real.sq_sqrt (by norm_num)
  have ht : (Real.sqrt 320)^2 = (320 : ℝ) := Real.sq_sqrt (by norm_num)
  have hspos : 0 < Real.sqrt 5 := Real.sqrt_pos.2 (by norm_num)
  have htn : 0 ≤ Real.sqrt 320 := Real.sqrt_nonneg _
  have hmul : (Real.sqrt 320 - 8 * Real.sqrt 5) *
      (Real.sqrt 320 + 8 * Real.sqrt 5) = 0 := by nlinarith
  have heq := (mul_eq_zero.mp hmul).resolve_right (ne_of_gt (by linarith))
  linarith

#print axioms square_area
#print axioms square_exists
#print axioms square_area_radical
end LeanMathProofs.Range0001_0050.N0014

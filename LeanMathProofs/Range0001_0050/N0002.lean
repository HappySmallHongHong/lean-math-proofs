import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

noncomputable section

/-!
# Austrian Mathematical Olympiad 2024, National Competition, Final Round (day 1), problem 1
Proposed by Walther Janous.
Source: https://oemo.at/OeMO/solutions/BWF/2024
We establish all admissible real constants, then all equality points for the least constant.
-/

namespace LeanMathProofs.Range0001_0050.N0002

def F (C x y : ℝ) : ℝ :=
  (x + y)^2 * (x^2 + y^2 + C) + (1 - x*y)^2

private theorem decompose (C x y : ℝ) :
    F C x y = (x^2 + x*y + y^2 - 1)^2 + (x - y)^2 +
      (C + 1) * (x + y)^2 := by
  unfold F
  ring

theorem admissible_iff (C : ℝ) :
    (∀ x y : ℝ, 0 ≤ F C x y) ↔ -1 ≤ C := by
  constructor
  · intro h
    let r : ℝ := Real.sqrt (1/3)
    have hr : r^2 = 1/3 := Real.sq_sqrt (by norm_num)
    have htest := h r r
    rw [decompose, show r*r = r^2 by ring, hr,
      show (r+r)^2 = 4*(1/3 : ℝ) by nlinarith only [hr]] at htest
    nlinarith
  · intro h x y
    rw [decompose]
    exact add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))
      (mul_nonneg (by linarith) (sq_nonneg _))

theorem least_constant : IsLeast {C : ℝ | ∀ x y : ℝ, 0 ≤ F C x y} (-1) := by
  constructor
  · exact (admissible_iff (-1)).2 le_rfl
  · intro C h
    exact (admissible_iff C).1 h

theorem equality_iff (x y : ℝ) :
    F (-1) x y = 0 ↔
      (x = Real.sqrt (1/3) ∧ y = Real.sqrt (1/3)) ∨
      (x = -Real.sqrt (1/3) ∧ y = -Real.sqrt (1/3)) := by
  let r : ℝ := Real.sqrt (1/3)
  have hr : r^2 = 1/3 := Real.sq_sqrt (by norm_num)
  rw [decompose]
  have hzero : (-1 : ℝ) + 1 = 0 := by norm_num
  rw [hzero, zero_mul, add_zero]
  change ((x^2 + x*y + y^2 - 1)^2 + (x-y)^2 = 0) ↔
    (x = r ∧ y = r) ∨ (x = -r ∧ y = -r)
  constructor
  · intro h
    have h1 : x^2 + x*y + y^2 - 1 = 0 := by
      have h1' : (x^2 + x*y + y^2 - 1)^2 = 0 := by
        nlinarith [sq_nonneg (x-y)]
      exact pow_eq_zero h1'
    have h2 : x = y := by
      have h2' : (x-y)^2 = 0 := by
        nlinarith [sq_nonneg (x^2 + x*y + y^2 - 1)]
      have hz : x-y=0 := pow_eq_zero h2'
      linarith
    rw [← h2] at h1
    have hfac : (x-r)*(x+r)=0 := by nlinarith
    rcases mul_eq_zero.mp hfac with hh | hh
    · left
      constructor <;> linarith
    · right
      constructor <;> linarith
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · have h1 : r^2 + r*r + r^2 - 1 = 0 := by nlinarith
      rw [h1, sub_self]
      norm_num
    · have h1 : (-r)^2 + (-r)*(-r) + (-r)^2 - 1 = 0 := by nlinarith
      rw [h1, sub_self]
      norm_num

#print axioms admissible_iff
#print axioms least_constant
#print axioms equality_iff

end LeanMathProofs.Range0001_0050.N0002

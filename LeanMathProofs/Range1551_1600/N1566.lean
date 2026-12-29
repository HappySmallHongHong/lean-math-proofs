import Mathlib
namespace LeanMathProofs.Range1551_1600.N1566
noncomputable def box (l t : ℝ) : ℝ :=
  if l=0 then Real.log (1+t) else ((1+t)^l - 1)/l
noncomputable def yj (l t : ℝ) : ℝ :=
  if 0≤t then box l t else -box (2-l) (-t)

theorem boxZero (l : ℝ) : box l 0 = 0 := by simp [box]
theorem origin (l : ℝ) : yj l 0 = 0 := by simp [yj, boxZero]
theorem reflection (l x : ℝ) : yj l (-x) = -yj (2-l) x := by
  rcases lt_trichotomy x 0 with h|h|h
  · have he : 2-(2-l)=l := by ring
    simp [yj, h.not_le, (neg_pos.mpr h).le, he]
  · simp [h, origin]
  · simp [yj, h.le, (neg_neg_of_pos h).not_le]
theorem identity (x : ℝ) : yj 1 x = x := by
  by_cases h : 0 ≤ x
  · simp [yj, h, box, Real.rpow_one]
  · have he : (2:ℝ)-1=1 := by norm_num
    rw [yj, if_neg h, he]
    simp [box, Real.rpow_one]
#print axioms origin
#print axioms reflection
#print axioms identity
end LeanMathProofs.Range1551_1600.N1566

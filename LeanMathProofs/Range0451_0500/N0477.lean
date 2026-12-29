import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
/-! Source: https://cemc.uwaterloo.ca/sites/default/files/documents/2025/2025FermatContest.html
Q19. Intersections of y=mx+7 with y=2 and y=0 give x=-5/m and -7/m.
Trapezium adjacent to x=0 has parallel sides 5/m,7/m and height 2.
Classify positive slopes giving area 3. -/
namespace LeanMathProofs.Range0451_0500.N0477
theorem slope_iff (m : ℝ) (hm : 0<m) :
    (5/m+7/m)*2/2=3 ↔ m=4 := by
  constructor
  · intro h
    field_simp at h
    linarith
  · intro h
    rw [h]
    norm_num
#print axioms slope_iff
end LeanMathProofs.Range0451_0500.N0477

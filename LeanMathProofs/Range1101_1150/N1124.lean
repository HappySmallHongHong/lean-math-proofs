import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-! CEMC Galois 2003 Q4(b). A=(1,4), B=(5,4), C=(5,8), D=(1,8).
The outside conditions for triangles CBF, ABF are x≥5,y≤4.
The line through (6,-1),(12,2) has y=x/2−4. -/
namespace LeanMathProofs.Range1101_1150.N1124

theorem exterior_area_point (x y : ℝ) :
    (5≤x ∧ y≤4 ∧ y=x/2-4 ∧ 2*(x-5)+2*(4-y)=16) ↔ x=10 ∧ y=1 := by
  constructor
  · rintro ⟨_,_,hl,ha⟩
    exact ⟨by linarith,by linarith⟩
  · rintro ⟨rfl,rfl⟩
    norm_num

#print axioms exterior_area_point
end LeanMathProofs.Range1101_1150.N1124

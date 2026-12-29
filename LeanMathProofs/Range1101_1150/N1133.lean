import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic

/-! CEMC Hypatia 2003 Q4(c). For square [1,5]×[4,8], visible area
is the sum of triangles over the exterior sides. A side of length4
contributes twice the nonnegative exterior perpendicular distance.
This is the explicit side-visibility coordinate model. -/
namespace LeanMathProofs.Range1101_1150.N1133

noncomputable def visible (x y : ℝ) : ℝ :=
  2*((if x≤1 then 1-x else if 5≤x then x-5 else 0) +
     (if y≤4 then 4-y else if 8≤y then y-8 else 0))

def perimeterSet (x y : ℝ) : Prop :=
  (x≤1 ∧ y≤4 ∧ x+y= -5) ∨
  (x≤1 ∧ 8≤y ∧ y-x=17) ∨
  (x= -9 ∧ 4≤y ∧ y≤8) ∨
  (5≤x ∧ y≤4 ∧ x-y=11) ∨
  (5≤x ∧ 8≤y ∧ x+y=23) ∨
  (x=15 ∧ 4≤y ∧ y≤8) ∨
  (y= -6 ∧ 1≤x ∧ x≤5) ∨
  (y=18 ∧ 1≤x ∧ x≤5)

theorem level_set_exact (x y : ℝ) : visible x y=20 ↔ perimeterSet x y := by
  unfold visible perimeterSet
  split_ifs <;> constructor
  all_goals intro h
  all_goals try
    (rcases h with h|h|h|h|h|h|h|h <;> rcases h with ⟨a,b,c⟩ <;> linarith)
  all_goals first
    | (left; exact ⟨by linarith,by linarith,by linarith⟩)
    | (right; left; exact ⟨by linarith,by linarith,by linarith⟩)
    | (right; right; left; exact ⟨by linarith,by linarith,by linarith⟩)
    | (right; right; right; left; exact ⟨by linarith,by linarith,by linarith⟩)
    | (right; right; right; right; left; exact ⟨by linarith,by linarith,by linarith⟩)
    | (right; right; right; right; right; left; exact ⟨by linarith,by linarith,by linarith⟩)
    | (right; right; right; right; right; right; left; exact ⟨by linarith,by linarith,by linarith⟩)
    | (right; right; right; right; right; right; right; exact ⟨by linarith,by linarith,by linarith⟩)

abbrev Point := ℝ × ℝ
noncomputable def edge (a b : Point) : ℝ :=
  Real.sqrt ((a.1-b.1)^2+(a.2-b.2)^2)

/-- The adjacent intersections of the eight line-segment equations. -/
noncomputable def perimeter : ℝ :=
  edge (-9,4) (-9,8) + edge (-9,8) (1,18) +
  edge (1,18) (5,18) + edge (5,18) (15,8) +
  edge (15,8) (15,4) + edge (15,4) (5,-6) +
  edge (5,-6) (1,-6) + edge (1,-6) (-9,4)

theorem perimeter_answer : perimeter=16+40*Real.sqrt 2 := by
  have hs : Real.sqrt 200 = 10*Real.sqrt 2 := by
    rw [show (200:ℝ)=100*2 by norm_num, Real.sqrt_mul (by norm_num : 0≤(100:ℝ))]
    norm_num
  norm_num [perimeter,edge,hs]
  ring

#print axioms level_set_exact
#print axioms perimeter_answer
end LeanMathProofs.Range1101_1150.N1133

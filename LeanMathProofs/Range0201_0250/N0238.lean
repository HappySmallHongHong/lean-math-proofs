import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
/-!
# Euclid 2011 Q6(b)
Source: https://cemc.uwaterloo.ca/sites/default/files/documents/2011/2011EuclidContest.pdf
Square [0,8]×[0,8]; parabola y=a(x-2)(x-6). For a≠0 its bottom-edge
intersections are exactly (2,0),(6,0); its values at x=0,8 are both 12a.
There are exactly two remaining boundary intersections in either regime:
on both vertical sides, at height 0<12a≤8, or on the top side, at
(t,8),(8-t,8), 0≤t<4. The symmetry follows from midpoint x=4.
At 12a=8 both descriptions agree (corner points). The case a=0 has an
entire bottom edge, not four distinct points. At top tangency t=4 only
three points occur, excluded. Each trapezoid area uses its two parallel
horizontal bases and their vertical distance.
-/
namespace LeanMathProofs.Range0201_0250.N0238
def SideRegime (a : ℝ) : Prop :=
  0<12*a ∧ 12*a≤8 ∧ (8+4)*(12*a)/2=36
def TopRegime (a : ℝ) : Prop :=
  ∃ t : ℝ, 0≤t ∧ t<4 ∧ a*(t-2)*(t-6)=8 ∧ (4+(8-2*t))*8/2=36

theorem symmetric_top_root (a t : ℝ) :
    a*((8-t)-2)*((8-t)-6)=a*(t-2)*(t-6) := by ring

theorem possible_parameters (a : ℝ) :
    SideRegime a ∨ TopRegime a ↔ a=1/2 ∨ a=32/9 := by
  constructor
  · rintro (⟨_,_,harea⟩|⟨t,_,_,hroot,harea⟩)
    · left; linarith
    · right
      have ht : t=3/2 := by linarith
      rw [ht] at hroot
      linarith
  · rintro (rfl|rfl)
    · exact Or.inl (by norm_num [SideRegime])
    · exact Or.inr ⟨3/2,by norm_num,by norm_num,by norm_num,by norm_num⟩
#print axioms symmetric_top_root
#print axioms possible_parameters
end LeanMathProofs.Range0201_0250.N0238

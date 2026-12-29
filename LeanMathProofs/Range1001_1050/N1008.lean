import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-! CEMC 2010 Galois Q4(b). Cartesian triangle area. Midpoint D,
E one third from A to C, F three quarters from A to D. -/
namespace LeanMathProofs.Range1001_1050.N1008


abbrev Point := ℝ × ℝ

def twiceArea (a b c : Point) : ℝ :=
  |(b.1-a.1)*(c.2-a.2)-(b.2-a.2)*(c.1-a.1)|

noncomputable def midpoint (b c : Point) : Point := ((b.1+c.1)/2,(b.2+c.2)/2)
noncomputable def oneThird (a c : Point) : Point := ((2*a.1+c.1)/3,(2*a.2+c.2)/3)
noncomputable def threeQuarters (a d : Point) : Point := ((a.1+3*d.1)/4,(a.2+3*d.2)/4)

theorem ratio (a b c : Point) :
    twiceArea a b c = 24 * twiceArea (midpoint b c) (oneThird a c)
      (threeQuarters a (midpoint b c)) := by
  unfold twiceArea midpoint oneThird threeQuarters
  dsimp
  have h :
      (b.1-a.1)*(c.2-a.2)-(b.2-a.2)*(c.1-a.1) =
      24 * (((2*a.1+c.1)/3 - (b.1+c.1)/2) *
        ((a.2+3*((b.2+c.2)/2))/4 - (b.2+c.2)/2) -
        ((2*a.2+c.2)/3 - (b.2+c.2)/2) *
        ((a.1+3*((b.1+c.1)/2))/4 - (b.1+c.1)/2)) := by ring
  rw [h, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 24)]

theorem area_answer (a b c : Point)
    (h : twiceArea (midpoint b c) (oneThird a c)
      (threeQuarters a (midpoint b c)) = 34) : twiceArea a b c / 2 = 408 := by
  rw [ratio, h]
  norm_num

#print axioms ratio
#print axioms area_answer
end LeanMathProofs.Range1001_1050.N1008

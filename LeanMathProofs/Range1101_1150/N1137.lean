import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic

/-! CEMC Hypatia 2005 Q3(b). Cartesian equilateral triangle A=(0,0),
B=(2,2√3), C=(4,0). P,Q,R are each one quarter of the way along
AB,BC,CA, respectively. Use absolute determinant for area. -/
namespace LeanMathProofs.Range1101_1150.N1137

abbrev Point := ℝ × ℝ
noncomputable def quarter (a b : Point) : Point :=
  ((3*a.1+b.1)/4,(3*a.2+b.2)/4)
noncomputable def area (a b c : Point) : ℝ :=
  |(b.1-a.1)*(c.2-a.2)-(b.2-a.2)*(c.1-a.1)|/2

theorem inner_areas :
    let A : Point := (0,0)
    let B : Point := (2,2*Real.sqrt 3)
    let C : Point := (4,0)
    let P := quarter A B
    let Q := quarter B C
    let R := quarter C A
    area P B Q = 3*Real.sqrt 3/4 ∧ area P Q R = 7*Real.sqrt 3/4 := by
  have hs : 0<Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  dsimp [quarter,area]
  have h1 : ((2:ℝ)-(3*0+2)/4)*( (3*(2*Real.sqrt 3)+0)/4-(3*0+2*Real.sqrt 3)/4) -
      (2*Real.sqrt 3-(3*0+2*Real.sqrt 3)/4)*((3*2+4)/4-(3*0+2)/4) =
      -3*Real.sqrt 3/2 := by ring
  rw [h1,abs_of_neg (by linarith)]
  constructor
  · ring
  · have h2 : 0 < Real.sqrt 3 := hs
    have hval : ((3*2+4)/4-(3*0+2)/4)*((3*0+0)/4-(3*0+2*Real.sqrt 3)/4) -
      ((3*(2*Real.sqrt 3)+0)/4-(3*0+2*Real.sqrt 3)/4)*((3*4+0)/4-(3*0+2)/4) =
      -7*Real.sqrt 3/2 := by ring
    rw [hval, abs_of_neg (by linarith)]
    ring

#print axioms inner_areas
end LeanMathProofs.Range1101_1150.N1137

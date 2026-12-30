import Mathlib
/- OjaTriangleOutlyingness — CRAN ddalpha depth.simplicialVolume Details Oja outlyingness average simplex volume
Actual three noncollinear planar points, average of three triangle areas; exact lower bound1/6 with full equality region simplex, interior/exterior witness. Oja outlyingness only, not covariance-normalized depth.
https://raw.githubusercontent.com/cran/ddalpha/master/man/depth.simplicialVolume.Rd -/
namespace LeanMathProofs.Range2001_2050.N2003
def twiceArea (a b c : ℝ×ℝ) := |(b.1-a.1)*(c.2-a.2)-(b.2-a.2)*(c.1-a.1)|
noncomputable def out (x y:ℝ) := (twiceArea (x,y) (0,0) (1,0)+twiceArea (x,y) (0,0) (0,1)+twiceArea (x,y) (1,0) (0,1))/6
theorem actual_triangle (x y:ℝ) :
    out x y=(|x|+|y|+|1-x-y|)/6 := by
  unfold out twiceArea
  simp only [Prod.fst,Prod.snd]
  rw [show (0-x)*(0-y)-(0-y)*(1-x)=y by ring,
      show (0-x)*(1-y)-(0-y)*(0-x)= -x by ring,
      show (1-x)*(1-y)-(0-y)*(0-x)=1-x-y by ring,abs_neg]
  ring
theorem lower_bound (x y:ℝ) : 1/6≤out x y := by
  rw [actual_triangle]
  linarith [le_abs_self x,le_abs_self y,le_abs_self (1-x-y)]
theorem minimum_region (x y:ℝ) : out x y=1/6 ↔ 0≤x ∧ 0≤y ∧ x+y≤1 := by
  rw [actual_triangle]
  constructor
  · intro h
    have hx := le_abs_self x
    have hy := le_abs_self y
    have hz := le_abs_self (1-x-y)
    have nx := neg_le_abs x
    have ny := neg_le_abs y
    have nz := neg_le_abs (1-x-y)
    constructor
    · linarith
    constructor <;> linarith
  · rintro ⟨hx,hy,hz⟩
    rw [abs_of_nonneg hx,abs_of_nonneg hy,abs_of_nonneg (by linarith : 0≤1-x-y)]
    ring
theorem interior_and_exterior : out (1/3) (1/3)=1/6 ∧ out 2 0=1/2 := by
  rw [actual_triangle,actual_triangle];norm_num [abs_of_nonneg (show 0≤(1:ℝ)/3 by norm_num)]
#print axioms actual_triangle
#print axioms lower_bound
#print axioms minimum_region
#print axioms interior_and_exterior
end LeanMathProofs.Range2001_2050.N2003

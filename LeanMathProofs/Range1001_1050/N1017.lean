import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic

/-! CEMC 2010 Hypatia Q3(c,d). Normalize the square to A=(0,4), B=(4,4),
C=(4,0), D=(0,0). The equilateral vertex E lies below AB, and P lies
on both AC and BE. The horizontal distance to BC is x. -/
namespace LeanMathProofs.Range1001_1050.N1017
theorem solve (u v X Y t x : ℝ)
    (hev : v < 4) (hea : u^2+(v-4)^2=16)
    (heb : (u-4)^2+(v-4)^2=16)
    (hac : X+Y=4) (hpx : X=4+t*(u-4)) (hpy : Y=4+t*(v-4))
    (_ht : 0≤t ∧ t≤1) (hx : x=4-X) :
    x=2*Real.sqrt 3-2 ∧
    |X*(v-4)-(Y-4)*u|/2=8*Real.sqrt 3-12 := by
  have hs : (Real.sqrt 3)^2=3 := Real.sq_sqrt (by norm_num)
  have hsp : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hu : u=2 := by nlinarith
  have hv : v=4-2*Real.sqrt 3 := by
    rw [hu] at hea
    nlinarith
  rw [hu] at hpx
  rw [hv] at hpy
  have ht' : t=Real.sqrt 3-1 := by
    have h₁ : t*(1+Real.sqrt 3)=2 := by nlinarith
    have h₂ : (Real.sqrt 3-1)*(1+Real.sqrt 3)=2 := by nlinarith
    have heq : (t-(Real.sqrt 3-1))*(1+Real.sqrt 3)=0 := by
      calc
        _ = t*(1+Real.sqrt 3)-(Real.sqrt 3-1)*(1+Real.sqrt 3) := by ring
        _ = 0 := by rw [h₁,h₂]; norm_num
    exact sub_eq_zero.mp ((mul_eq_zero.mp heq).resolve_right (by positivity))
  have hX : X=6-2*Real.sqrt 3 := by rw [ht'] at hpx; linarith
  have hY : Y=2*Real.sqrt 3-2 := by linarith
  have hdet : X*(v-4)-(Y-4)*u=24-16*Real.sqrt 3 := by rw [hX,hv,hY,hu]; nlinarith
  have hs' : 3/2 < Real.sqrt 3 := by nlinarith
  constructor
  · linarith
  · rw [hdet, abs_of_nonpos (by linarith)]
    ring
#print axioms solve
end LeanMathProofs.Range1001_1050.N1017

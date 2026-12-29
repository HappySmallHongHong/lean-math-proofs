import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
/-! CEMC Fryer 2016 Q3(c). Place R at origin, KM horizontal,
K=(-x,0), M=(2x+2,0), L=(0,6), N=(0,-12). The median endpoints
P and Q are midpoints of LM and MN. KPMQ is the union of triangles
KPM and KMQ along KM; their heights are P_y and -Q_y. -/
namespace LeanMathProofs.Range0851_0900.N0894
theorem answer (x : ℝ) (hx : 0<x) :
    (∃ px py qx qy : ℝ, 2*px=2*x+2 ∧ 2*py=6 ∧
      2*qx=2*x+2 ∧ 2*qy= -12 ∧
      (3*x+2)*py/2+(3*x+2)*(-qy)/2=63) ↔ x=4 := by
  constructor
  · rintro ⟨px,py,qx,qy,_,hp,_,hq,ha⟩
    have hp' : py=3 := by linarith
    have hq' : qy= -6 := by linarith
    rw [hp',hq'] at ha
    linarith
  · rintro rfl
    exact ⟨5,3,5,-6,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num⟩
#print axioms answer
end LeanMathProofs.Range0851_0900.N0894

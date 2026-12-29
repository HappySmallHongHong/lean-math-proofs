import Mathlib

/- CMS CLMC2025 B5. Circle x²+y²=100, line y=(x+50)/7: distinct intersections separated by 10√2.
   Exact coordinate squared-distance relation. Official solution Q10. -/

namespace LeanMathProofs.Range1651_1700.N1652
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000

theorem chord (x y u v : ℝ) (h1 : x^2+y^2=100) (h2 : u^2+v^2=100)
    (h3 : y=(x+50)/7) (h4 : v=(u+50)/7) (h5 : x≠u) :
    (x-u)^2+(y-v)^2=(10*Real.sqrt 2)^2 := by
  rw [h3] at h1; rw [h4] at h2
  have hx : (x-6)*(x+8)=0 := by nlinarith
  have hu : (u-6)*(u+8)=0 := by nlinarith
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  rcases mul_eq_zero.mp hx with A|A <;> rcases mul_eq_zero.mp hu with B|B
  · exfalso; apply h5; linarith
  · have X : x=6 := by linarith
    have U : u = -8 := by linarith
    rw [h3,h4,X,U]; nlinarith
  · have X : x = -8 := by linarith
    have U : u=6 := by linarith
    rw [h3,h4,X,U]; nlinarith
  · exfalso; apply h5; linarith

#print axioms chord
end LeanMathProofs.Range1651_1700.N1652

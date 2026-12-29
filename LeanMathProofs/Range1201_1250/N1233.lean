import Mathlib.Tactic
namespace LeanMathProofs.Range1201_1250.N1233
/-! CMS COMC 1998 A6. By exchanging B,C if needed, put A=(0,0),
B=(60,0), C=(0,80), D=((1-t)*60,t*80). BC=100.
Equal perimeters cancel the common segment AD.
The length is the nonnegative square root of the squared distance. -/
theorem length (t d : ℝ) (hd : 0≤d)
    (perim : 60+100*t=80+100*(1-t))
    (dist : d^2=((1-t)*60)^2+(t*80)^2) :
    d=24*Real.sqrt 5 := by
  have ht : t=3/5 := by linarith
  rw [ht] at dist
  have hs := Real.sq_sqrt (show (0:ℝ)≤5 by norm_num)
  have hn := Real.sqrt_nonneg 5
  nlinarith [sq_nonneg (d-24*Real.sqrt 5)]
#print axioms length
end LeanMathProofs.Range1201_1250.N1233

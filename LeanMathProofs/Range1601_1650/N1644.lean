import Mathlib

/- CMS CLMC2026 B3. Line/parabola chord of length 9√2 forces intercept 20 and digit sum 2.
   Exact coordinate squared-distance model; digit sum of proven intercept. -/

namespace LeanMathProofs.Range1601_1650.N1644
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000

theorem intercept (b : ℕ) (x y : ℝ)
    (hx : x^2=x+b) (hy : y^2=y+b)
    (hd : 2*(x-y)^2=(9*Real.sqrt 2)^2) : b=20 := by
  have hs : (Real.sqrt 2)^2=2 := Real.sq_sqrt (by norm_num)
  have hd' : (x-y)^2=81 := by nlinarith
  have hxy : x-y ≠ 0 := by intro H; rw [H] at hd'; norm_num at hd'
  have hf : (x-y)*(x+y-1)=0 := by nlinarith
  have hsum : x+y=1 := by rcases mul_eq_zero.mp hf with H|H; contradiction; linarith
  have hsum2 : (x+y)^2=1 := by rw [hsum]; norm_num
  have hb : (b:ℝ)=20 := by nlinarith
  exact_mod_cast hb
theorem digit_sum : 20/10+20%10=(2:ℕ) := by decide

#print axioms intercept
#print axioms digit_sum
end LeanMathProofs.Range1601_1650.N1644

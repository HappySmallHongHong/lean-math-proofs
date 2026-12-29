import Mathlib.Data.Real.Basic
import Mathlib.Tactic

namespace LeanMathProofs.Range0451_0500.N0460

/-- Algebraic form of the French source's cube-root relation.
The square roots are represented by their nonnegative roots u and v. -/
theorem rational_cube (a b x y : ℚ) (u v : ℝ)
    (_hu0 : 0≤u) (_hv0 : 0≤v)
    (hu : u^2=(a:ℝ)) (hv : v^2=(x:ℝ))
    (hirr : ¬ ∃ q : ℚ, (q:ℝ)=u)
    (h : u+(b:ℝ)=(v+(y:ℝ))^3) :
    a-b^2=(x-y^2)^3 := by
  classical
  let t : ℚ := x+3*y^2
  let s : ℚ := 3*x*y+y^3-b
  have hqs : u=(t:ℝ)*v+(s:ℝ) := by
    dsimp [t,s]
    push_cast
    linear_combination h + (v+3*(y:ℝ))*hv
  have hr : 2*(s:ℝ)*u=(a:ℝ)+(s:ℝ)^2-(t:ℝ)^2*(x:ℝ) := by
    have he : (u-(s:ℝ))^2=(t:ℝ)^2*(x:ℝ) := by rw [hqs,add_sub_cancel_right,mul_pow,hv]
    nlinarith
  have hs : s=0 := by
    by_contra hne
    apply hirr
    refine ⟨(a+s^2-t^2*x)/(2*s),?_⟩
    push_cast
    apply (div_eq_iff (mul_ne_zero (by norm_num) (by exact_mod_cast hne))).2
    nlinarith
  have ha : a=t^2*x := by
    rw [hs] at hr
    have hh : (a:ℝ)=(t:ℝ)^2*(x:ℝ) := by norm_num at hr; linarith
    exact_mod_cast hh
  have hb : b=3*x*y+y^3 := by dsimp [s] at hs; linarith
  rw [ha,hb]
  dsimp [t]
  ring

#print axioms rational_cube
end LeanMathProofs.Range0451_0500.N0460

import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
/- Sababheh–Furuichi–Moradi, JMI17(2023), Thm2.4 pp354–355,
   https://files.ele-math.com/articles/jmi-17-24.pdf#page=6.
   Strengthened superadditivity of a 2-radical convex function. -/
namespace LeanMathProofs.Range0901_0950.N0918
open Set
theorem solution (f:ℝ→ℝ) (hf:ConvexOn ℝ (Ici 0) (fun x=>f (Real.sqrt x))) (h0:f 0=0)
    (a b:ℝ) (ha:0<a) (hb:0<b) : f a+f b≤(a^2+b^2)/(a+b)^2*f (a+b) := by
  let g (x:ℝ):=f (Real.sqrt x)
  have hg0:g 0=0:=by simp [g,h0]
  have hS:0<a+b:=add_pos ha hb
  let s:ℝ:=(a+b)^2
  have hs:0<s:=sq_pos_of_pos hS
  have scale (u:ℝ) (hu:0≤u) (hus:u≤a+b) : f u≤u^2/s*f (a+b) := by
    let v:=u^2/s
    have hv:0≤v:=div_nonneg (sq_nonneg _) hs.le
    have hv':v≤1:=(div_le_one hs).mpr (by dsimp [s]; nlinarith [mul_nonneg (sub_nonneg.mpr hus) (show 0≤a+b+u by linarith)])
    have H:=hf.2 (show s∈Ici 0 from hs.le) (show (0:ℝ)∈Ici 0 by simp) hv (sub_nonneg.mpr hv') (by ring :v+(1-v)=1)
    change g (v*s+(1-v)*0)≤v*g s+(1-v)*g 0 at H
    have E:v*s=u^2:=div_mul_cancel₀ _ hs.ne'
    rw [mul_zero,add_zero,E,hg0,mul_zero,add_zero] at H
    have F:g (u^2)=f u:=by dsimp [g]; rw [Real.sqrt_sq hu]
    have G:g s=f (a+b):=by dsimp [g,s]; rw [Real.sqrt_sq hS.le]
    rw [F,G] at H
    exact H
  have A:=scale a ha.le (by linarith)
  have B:=scale b hb.le (by linarith)
  have H:=add_le_add A B
  rw [←add_mul,←add_div] at H
  exact H
#print axioms solution
end LeanMathProofs.Range0901_0950.N0918

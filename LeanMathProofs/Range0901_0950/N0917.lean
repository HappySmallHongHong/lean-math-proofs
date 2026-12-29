import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
/- Sababheh–Furuichi–Moradi, JMI17(2023), Theorem2.6 p356,
   https://files.ele-math.com/articles/jmi-17-24.pdf#page=8.
   Extrapolated quadratic coefficient reverse for radical-convex f. -/
namespace LeanMathProofs.Range0901_0950.N0917
open Set
private theorem right (f:ℝ→ℝ) (hf:ConvexOn ℝ (Ici 0) (fun x=>f (Real.sqrt x))) (h0:f 0=0)
    (a b t:ℝ) (ha:0<a) (hab:a<b) (ht:1<t) :
    (1-t)*f a+t*f b≤((1-t)*a^2+t*b^2)/((1-t)*a+t*b)^2*f ((1-t)*a+t*b) := by
  let g (x:ℝ):=f (Real.sqrt x)
  let x:= (1-t)*a+t*b
  let y:= (1-t)*a^2+t*b^2
  have hx:0<x := by dsimp [x];nlinarith
  have hy:0<y := by dsimp [y];nlinarith [mul_pos (sub_pos.mpr ht) (show 0<b^2-a^2 by nlinarith)]
  have H0:g 0=0 := by simp [g,h0]
  let s:=1/t
  have hs:0≤s := by positivity
  have hs':s≤1 := (div_le_one (by linarith :0<t)).mpr ht.le
  have E:(1-s)*a^2+s*y=b^2 := by dsimp [s,y];field_simp [show t≠0 by linarith];ring
  have J:=hf.2 (show a^2∈Ici 0 from sq_nonneg a) (show y∈Ici 0 from hy.le) (sub_nonneg.mpr hs') hs (by ring :1-s+s=1)
  change g ((1-s)*a^2+s*y)≤(1-s)*g (a^2)+s*g y at J
  rw [E] at J
  have A:g (a^2)=f a := by dsimp [g]; rw [Real.sqrt_sq ha.le]
  have B:g (b^2)=f b := by dsimp [g]; rw [Real.sqrt_sq (ha.trans hab).le]
  rw [A,B] at J
  have H:=mul_le_mul_of_nonneg_right J (show 0≤t by linarith)
  have K:((1-s)*f a+s*g y)*t=(t-1)*f a+g y := by dsimp [s];field_simp [show t≠0 by linarith]
  rw [K] at H
  have hxy:y≤x^2 := by dsimp [x,y];nlinarith [mul_nonneg (show 0≤t*(t-1) from mul_nonneg (by linarith) (by linarith)) (sq_nonneg (a-b))]
  let u:=y/x^2
  have hu:0≤u := by positivity
  have hu':u≤1 := (div_le_one (sq_pos_of_pos hx)).mpr hxy
  have J2:=hf.2 (show x^2∈Ici 0 from sq_nonneg x) (show (0:ℝ)∈Ici 0 by simp) hu (sub_nonneg.mpr hu') (by ring :u+(1-u)=1)
  change g (u*x^2+(1-u)*0)≤u*g (x^2)+(1-u)*g 0 at J2
  have F:u*x^2=y := div_mul_cancel₀ _ (pow_ne_zero 2 hx.ne')
  rw [mul_zero,add_zero,F,H0,mul_zero,add_zero,show g (x^2)=f x by dsimp [g]; rw [Real.sqrt_sq hx.le]] at J2
  change (1-t)*f a+t*f b≤u*f x
  linarith
theorem solution (f:ℝ→ℝ) (hf:ConvexOn ℝ (Ici 0) (fun x=>f (Real.sqrt x))) (h0:f 0=0)
    (a b t:ℝ) (H:(0<a∧a<b∧1<t)∨(0<b∧b<a∧t<0)) :
    (1-t)*f a+t*f b≤((1-t)*a^2+t*b^2)/((1-t)*a+t*b)^2*f ((1-t)*a+t*b) := by
  rcases H with ⟨ha,hab,ht⟩|⟨hb,hba,ht⟩
  · exact right f hf h0 a b t ha hab ht
  · have J:=right f hf h0 b a (1-t) hb hba (by linarith)
    rw [show 1-(1-t)=t by ring] at J
    rw [add_comm (t*f b) ((1-t)*f a),add_comm (t*b^2) ((1-t)*a^2),add_comm (t*b) ((1-t)*a)] at J
    exact J
#print axioms solution
end LeanMathProofs.Range0901_0950.N0917

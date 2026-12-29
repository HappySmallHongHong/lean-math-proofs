import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
/- Sababheh–Furuichi–Moradi, JMI17(2023), Theorem2.1 p351,
   https://files.ele-math.com/articles/jmi-17-24.pdf#page=3.
   Refined radical Jensen gap with additional midpoint correction. -/
namespace LeanMathProofs.Range0901_0950.N0915
open Set
private theorem core (f:ℝ→ℝ) (hf:ConvexOn ℝ (Ici 0) (fun x=>f (Real.sqrt x))) (h0:f 0=0)
    (a b t:ℝ) (ha:0≤a) (hb:0≤b) (ht:0≤t) (ht':t≤1) :
    f ((1-t)*a+t*b)+f (Real.sqrt (t*(1-t))*|a-b|)≤(1-t)*f a+t*f b := by
  let g (x:ℝ):=f (Real.sqrt x)
  have hg0:g 0=0 := by simp [g,h0]
  have scale (u s:ℝ) (hu:0≤u) (hs:0≤s) (hs':s≤1) : g (s*u)≤s*g u := by
    have H:=hf.2 (show u∈Ici 0 from hu) (show (0:ℝ)∈Ici 0 by simp) hs (sub_nonneg.mpr hs') (by ring :s+(1-s)=1)
    change g (s*u+(1-s)*0)≤s*g u+(1-s)*g 0 at H
    simpa [hg0] using H
  have add (u v:ℝ) (hu:0≤u) (hv:0≤v) : g u+g v≤g (u+v) := by
    by_cases hz:u+v=0
    · have A:u=0 := by linarith
      have B:v=0 := by linarith
      simp [A,B,hg0]
    have hz':0<u+v := lt_of_le_of_ne (add_nonneg hu hv) (Ne.symm hz)
    have U:=scale (u+v) (u/(u+v)) hz'.le (div_nonneg hu hz'.le) ((div_le_one hz').mpr (by linarith))
    have V:=scale (u+v) (v/(u+v)) hz'.le (div_nonneg hv hz'.le) ((div_le_one hz').mpr (by linarith))
    rw [div_mul_cancel₀ _ hz] at U V
    have E:u/(u+v)+v/(u+v)=1 := by rw [←add_div,div_self hz]
    have H := add_le_add U V
    rw [←add_mul,E,one_mul] at H
    exact H
  let u:ℝ := ((1-t)*a+t*b)^2
  let v:ℝ := t*(1-t)*(a-b)^2
  have hu:0≤u := sq_nonneg _
  have hv:0≤v := mul_nonneg (mul_nonneg ht (sub_nonneg.mpr ht')) (sq_nonneg _)
  have A:=add u v hu hv
  have E:u+v=(1-t)*a^2+t*b^2 := by dsimp [u,v];ring
  rw [E] at A
  have B := hf.2 (show a^2∈Ici 0 from sq_nonneg a) (show b^2∈Ici 0 from sq_nonneg b) (sub_nonneg.mpr ht') ht (by ring :1-t+t=1)
  change g ((1-t)*a^2+t*b^2)≤(1-t)*g (a^2)+t*g (b^2) at B
  have Z : g u=f ((1-t)*a+t*b) := by dsimp [u,g];rw [Real.sqrt_sq (add_nonneg (mul_nonneg (sub_nonneg.mpr ht') ha) (mul_nonneg ht hb))]
  have W : g v=f (Real.sqrt (t*(1-t))*|a-b|) := by dsimp [v,g];rw [Real.sqrt_mul (mul_nonneg ht (sub_nonneg.mpr ht')),Real.sqrt_sq_eq_abs]
  have L:g (a^2)=f a := by dsimp [g]; rw [Real.sqrt_sq ha]
  have R:g (b^2)=f b := by dsimp [g]; rw [Real.sqrt_sq hb]
  rw [L,R] at B
  rw [Z,W] at A
  exact A.trans B
theorem solution (f:ℝ→ℝ) (hf:ConvexOn ℝ (Ici 0) (fun x=>f (Real.sqrt x))) (h0:f 0=0)
    (a b t:ℝ) (ha:0≤a) (hb:0≤b) (ht:0≤t) (ht':t≤1) :
    let r:=min t (1-t)
    f ((1-t)*a+t*b)+f (Real.sqrt (r*|1-2*t|/2)*|a-b|)+
      2*r*((f a+f b)/2-f ((a+b)/2))≤(1-t)*f a+t*f b := by
  dsimp
  have hm:0≤(a+b)/2 := by positivity
  by_cases H:t≤1/2
  · rw [min_eq_left (by linarith),abs_of_nonneg (by linarith :0≤1-2*t)]
    have J := core f hf h0 a ((a+b)/2) (2*t) ha hm (by positivity) (by linarith)
    have E:(1-2*t)*a+2*t*((a+b)/2)=(1-t)*a+t*b := by ring
    rw [E] at J
    have F:Real.sqrt (2*t*(1-2*t))*|a-(a+b)/2|=Real.sqrt (t*(1-2*t)/2)*|a-b| := by
      rw [show a-(a+b)/2=(a-b)/2 by ring,abs_div,abs_of_nonneg (by norm_num :0≤(2:ℝ))]
      have e:2*t*(1-2*t)=4*(t*(1-2*t)/2) := by ring
      rw [e,Real.sqrt_mul (by norm_num :0≤(4:ℝ))]
      norm_num
      ring
    rw [F] at J
    nlinarith
  · rw [min_eq_right (by linarith),abs_of_nonpos (by linarith :1-2*t≤0)]
    have J:=core f hf h0 b ((a+b)/2) (2*(1-t)) hb hm (mul_nonneg (by norm_num) (sub_nonneg.mpr ht')) (by linarith)
    have E:(1-2*(1-t))*b+2*(1-t)*((a+b)/2)=(1-t)*a+t*b := by ring
    rw [E] at J
    have F:Real.sqrt (2*(1-t)*(1-2*(1-t)))*|b-(a+b)/2|=Real.sqrt ((1-t)*(-(1-2*t))/2)*|a-b| := by
      rw [show b-(a+b)/2=-(a-b)/2 by ring,abs_div,abs_neg,abs_of_nonneg (by norm_num :0≤(2:ℝ))]
      have e:2*(1-t)*(1-2*(1-t))=4*((1-t)*(-(1-2*t))/2) := by ring
      rw [e,Real.sqrt_mul (by norm_num :0≤(4:ℝ))]
      norm_num
      ring
    rw [F] at J
    nlinarith
#print axioms solution
end LeanMathProofs.Range0901_0950.N0915

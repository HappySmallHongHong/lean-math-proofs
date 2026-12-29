import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
/- Sababheh–Furuichi–Moradi, JMI17(2023), Theorem2.5 p355–356,
   https://files.ele-math.com/articles/jmi-17-24.pdf#page=7.
   Reversed extrapolation with the radical gap correction. -/
namespace LeanMathProofs.Range0901_0950.N0914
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
    (a b t:ℝ) (ha:0≤a) (hb:0≤b) (hx:0≤(1+t)*a-t*b) :
    (0≤t → (1+t)*f a-t*f b+(1+t)*f (Real.sqrt t*|a-b|)≤f ((1+t)*a-t*b)) ∧
    (t≤ -1 → (1+t)*f a-t*f b-t*f (Real.sqrt (-(1+t))*|a-b|)≤f ((1+t)*a-t*b)) := by
  let x:ℝ := (1+t)*a-t*b
  constructor
  · intro ht
    have hd:0<1+t := by linarith
    let u:=t/(1+t)
    have hu:0≤u := div_nonneg ht hd.le
    have hu':u≤1 := (div_le_one hd).mpr (by linarith)
    have H:=core f hf h0 x b u hx hb hu hu'
    have E:(1-u)*x+u*b=a := by dsimp [u,x];field_simp [hd.ne']
    have F:Real.sqrt (u*(1-u))*|x-b|=Real.sqrt t*|a-b| := by
      have U:u*(1-u)=t/(1+t)^2 := by dsimp [u];field_simp [hd.ne'];ring_nf;simp
      have X:x-b=(1+t)*(a-b) := by dsimp [x];ring
      rw [U,X,Real.sqrt_div ht,Real.sqrt_sq hd.le,abs_mul,abs_of_pos hd]
      field_simp [hd.ne'];ring
    rw [E,F] at H
    have J:=mul_le_mul_of_nonneg_right H hd.le
    have K:((1-u)*f x+u*f b)*(1+t)=f x+t*f b := by dsimp [u];field_simp [hd.ne']
    rw [K] at J
    change (1+t)*f a-t*f b+(1+t)*f (Real.sqrt t*|a-b|)≤f x
    nlinarith only [J]
  · intro ht
    have hd:0< -t := by linarith
    let u:ℝ := (1+t)/t
    have hu:0≤u := by
      dsimp [u]
      rw [←neg_div_neg_eq]
      exact div_nonneg (by linarith) hd.le
    have hu':u≤1 := (div_le_iff_of_neg (by linarith : t<0)).mpr (by linarith)
    have H:=core f hf h0 x a u hx ha hu hu'
    have E:(1-u)*x+u*a=b := by dsimp [u,x];field_simp [show t≠0 by linarith]
    have F:Real.sqrt (u*(1-u))*|x-a|=Real.sqrt (-(1+t))*|a-b| := by
      have U:u*(1-u)=(-(1+t))/(-t)^2 := by dsimp [u];field_simp [show t≠0 by linarith];ring_nf;simp
      have X:x-a=t*(a-b) := by dsimp [x];ring
      rw [U,X,Real.sqrt_div (by linarith :0≤ -(1+t)),Real.sqrt_sq hd.le,abs_mul,abs_of_neg (by linarith :t<0)]
      field_simp [hd.ne',show t≠0 by linarith];ring
    rw [E,F] at H
    have J:=mul_le_mul_of_nonneg_right H hd.le
    have K:((1-u)*f x+u*f a)*(-t)=f x-(1+t)*f a := by dsimp [u];field_simp [show t≠0 by linarith];ring
    rw [K] at J
    change (1+t)*f a-t*f b-t*f (Real.sqrt (-(1+t))*|a-b|)≤f x
    nlinarith only [J]
#print axioms solution
end LeanMathProofs.Range0901_0950.N0914

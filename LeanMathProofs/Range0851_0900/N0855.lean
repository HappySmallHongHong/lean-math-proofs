import Mathlib.Analysis.Convex.Slope
import Mathlib.Tactic
/- Yonghui Ren, JMI 20 (2026), Theorem 2.3, p.1151,
   https://files.ele-math.com/articles/jmi-20-69.pdf#page=5.
   Nonnegative convex function, increasing convex transform; midpoint-gap bounds. -/
namespace LeanMathProofs.Range0851_0900.N0855
open Set
private theorem increment (φ:ℝ→ℝ) (hc:ConvexOn ℝ univ φ) (hm:Monotone φ)
    (w z y x:ℝ) (hwz:w≤z) (hzx:z≤x) (hyx:y≤x) (hlen:z-w≤x-y) :
    φ z-φ w≤φ x-φ y := by
  by_cases H:w=x
  · have h:z=x := by linarith
    subst w;subst z
    linarith [hm hyx]
  have hd:0<x-w := sub_pos.mpr (lt_of_le_of_ne (hwz.trans hzx) H)
  let t:ℝ := (z-w)/(x-w)
  have ht:0≤t := div_nonneg (sub_nonneg.mpr hwz) hd.le
  have ht':t≤1 := (div_le_one hd).mpr (by linarith)
  have E : (1-t)*w+t*x=z := by dsimp [t];field_simp [hd.ne'];ring
  have F : t*w+(1-t)*x=x-(z-w) := by linarith
  have h1:=hc.2 (show w∈univ by trivial) (show x∈univ by trivial) (sub_nonneg.mpr ht') ht (by ring : 1-t+t=1)
  have h2:=hc.2 (show w∈univ by trivial) (show x∈univ by trivial) ht (sub_nonneg.mpr ht') (by ring : t+(1-t)=1)
  simp only [smul_eq_mul,E] at h1
  simp only [smul_eq_mul,F] at h2
  have h3:=hm (show y≤x-(z-w) by linarith)
  linarith

noncomputable def chord (f:ℝ→ℝ) (x y t:ℝ) := (1-t)*f x+t*f y
noncomputable def gap (f:ℝ→ℝ) (x y t:ℝ) := chord f x y t-f ((1-t)*x+t*y)
private theorem bounds (I:Set ℝ) (f:ℝ→ℝ) (hf:ConvexOn ℝ I f) (x y:ℝ) (hx:x∈I) (hy:y∈I)
    (t:ℝ) (ht:0≤t) (ht':t≤1) :
    2*min t (1-t)*gap f x y (1/2) ≤ gap f x y t ∧
    gap f x y t ≤ 2*max t (1-t)*gap f x y (1/2) := by
  let g:=gap f x y
  have hg : ConcaveOn ℝ (Icc (0:ℝ) 1) g := by
    refine ⟨convex_Icc _ _,?_⟩
    intro u hu v hv a b ha hb hab
    have hu' : (1-u)*x+u*y∈I := by
      simpa [smul_eq_mul] using hf.1 hx hy (sub_nonneg.mpr hu.2) hu.1 (by ring : 1-u+u=1)
    have hv' : (1-v)*x+v*y∈I := by
      simpa [smul_eq_mul] using hf.1 hx hy (sub_nonneg.mpr hv.2) hv.1 (by ring : 1-v+v=1)
    have H:=hf.2 hu' hv' ha hb hab
    simp only [smul_eq_mul] at H ⊢
    dsimp [g,gap,chord]
    have E : a*((1-u)*x+u*y)+b*((1-v)*x+v*y)=(1-(a*u+b*v))*x+(a*u+b*v)*y := by
      linear_combination (x)*(hab)
    rw [E] at H
    nlinarith only [H,hab,show (a+b-1)*f x=0 by rw [hab];ring]
  have z : g 0=0 := by simp [g,gap,chord]
  have o : g 1=0 := by simp [g,gap,chord]
  have hm : (1/2:ℝ)∈Icc 0 1 := by norm_num
  have h0 : (0:ℝ)∈Icc 0 1 := by norm_num
  have h1 : (1:ℝ)∈Icc 0 1 := by norm_num
  have hT : t∈Icc (0:ℝ) 1 := ⟨ht,ht'⟩
  by_cases H:t≤1/2
  · rw [min_eq_left (by linarith),max_eq_right (by linarith)]
    have L:=hg.2 h0 hm (show 0≤1-2*t by linarith) (show 0≤2*t by positivity) (by ring : 1-2*t+2*t=1)
    simp only [smul_eq_mul,mul_zero,zero_add,z] at L
    have E : 2*t*(1/2)=t := by ring
    rw [E] at L
    let a:ℝ := (1/2)/(1-t)
    have hd:0<1-t := by linarith
    have ha:0≤a := by positivity
    have ha':a≤1 := (div_le_one hd).mpr (by linarith)
    have U:=hg.2 hT h1 ha (sub_nonneg.mpr ha') (by ring : a+(1-a)=1)
    simp only [smul_eq_mul,o,mul_zero,add_zero,mul_one] at U
    have F : a*t+(1-a)=1/2 := by dsimp [a];field_simp [hd.ne'];ring
    rw [F] at U
    have U' := mul_le_mul_of_nonneg_right U hd.le
    have G : a*g t*(1-t)=g t/2 := by dsimp [a];field_simp [hd.ne'];ring
    rw [G] at U'
    exact ⟨L,by change g t≤2*(1-t)*g (1/2);linarith⟩
  · rw [min_eq_right (by linarith),max_eq_left (by linarith)]
    have L:=hg.2 hm h1 (show 0≤2*(1-t) by linarith) (show 0≤2*t-1 by linarith) (by ring : 2*(1-t)+(2*t-1)=1)
    simp only [smul_eq_mul,o,mul_zero,add_zero,mul_one] at L
    have E : 2*(1-t)*(1/2)+(2*t-1)=t := by ring
    rw [E] at L
    let a:ℝ := (1/2)/t
    have hd:0<t := by linarith
    have ha:0≤a := by positivity
    have ha':a≤1 := (div_le_one hd).mpr (by linarith)
    have U:=hg.2 h0 hT (sub_nonneg.mpr ha') ha (by ring : 1-a+a=1)
    simp only [smul_eq_mul,z,mul_zero,zero_add] at U
    have F : a*t=1/2 := by dsimp [a];field_simp;ring
    rw [F] at U
    have U' := mul_le_mul_of_nonneg_right U hd.le
    have G : a*g t*t=g t/2 := by dsimp [a];field_simp;ring
    rw [G] at U'
    exact ⟨L,by change g t≤2*t*g (1/2);nlinarith⟩

theorem solution (I:Set ℝ) (f φ:ℝ→ℝ) (hf:ConvexOn ℝ I f)
    (hn:∀ z∈I,0≤f z) (hc:ConvexOn ℝ univ φ) (hm:Monotone φ)
    (x y:ℝ) (hx:x∈I) (hy:y∈I) (t:ℝ) (ht:0≤t) (ht':t≤1) :
    let r:=min t (1-t)
    let R:=max t (1-t)
    let A:=chord f x y (1/2)
    let B:=f ((1-(1/2:ℝ))*x+(1/2:ℝ)*y)
    let C:=chord f x y t
    let D:=f ((1-t)*x+t*y)
    φ (2*r*A)-φ (2*r*B)≤φ C-φ D ∧
    φ C-φ D≤φ (2*R*A)-φ (2*R*B) := by
  dsimp
  have hM:=hf.2 hx hy (show 0≤1-(1/2:ℝ) by norm_num) (show 0≤(1/2:ℝ) by norm_num) (by ring : 1-(1/2:ℝ)+1/2=1)
  have hT:=hf.2 hx hy (sub_nonneg.mpr ht') ht (by ring : 1-t+t=1)
  simp only [smul_eq_mul] at hM hT
  have hM' : f ((1-(1/2:ℝ))*x+(1/2:ℝ)*y)≤chord f x y (1/2) := hM
  have hT' : f ((1-t)*x+t*y)≤chord f x y t := hT
  have H:=bounds I f hf x y hx hy t ht ht'
  have hr:0≤min t (1-t) := le_min ht (sub_nonneg.mpr ht')
  have hR:0≤max t (1-t) := ht.trans (le_max_left ..)
  have hA : 2*min t (1-t)*chord f x y (1/2)≤chord f x y t := by
    dsimp [chord]
    have h1:=mul_le_mul_of_nonneg_right (min_le_right t (1-t)) (hn x hx)
    have h2:=mul_le_mul_of_nonneg_right (min_le_left t (1-t)) (hn y hy)
    nlinarith
  have hB : chord f x y t≤2*max t (1-t)*chord f x y (1/2) := by
    dsimp [chord]
    have h1:=mul_le_mul_of_nonneg_right (le_max_right t (1-t)) (hn x hx)
    have h2:=mul_le_mul_of_nonneg_right (le_max_left t (1-t)) (hn y hy)
    nlinarith
  constructor
  · apply increment φ hc hm _ _ _ _ (mul_le_mul_of_nonneg_left hM' (by positivity)) hA hT'
    dsimp [gap] at H
    nlinarith only [H.1]
  · apply increment φ hc hm _ _ _ _ hT' hB (mul_le_mul_of_nonneg_left hM' (by positivity))
    dsimp [gap] at H
    nlinarith only [H.2]
#print axioms solution
end LeanMathProofs.Range0851_0900.N0855

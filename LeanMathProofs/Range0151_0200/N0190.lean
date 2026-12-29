import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Convex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
/-! Ren, Ighachane, Huy, Benchiheb (2026), A new class of log-convexity
inequalities and applications, J. Inequal. Appl. (2026) 64, Theorem 2.3 (i),(ii).
https://link.springer.com/article/10.1186/s13660-026-03473-0
At x=y=1 the source is undefined ordinarily; use Lean totalized rpow and division. No joint continuous extension is asserted.
-/
namespace LeanMathProofs.Range0151_0200.N0190

def LogConvex (f : ℝ → ℝ) : Prop :=
    (∀ u ∈ Set.Icc (0:ℝ) 1, 0<f u) ∧
      ConvexOn ℝ (Set.Icc 0 1) (fun u => Real.log (f u))

private theorem log_interp (f : ℝ → ℝ) (hf : LogConvex f)
    (x y a : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1)
    (ha : 0≤a) (ha1 : a≤1) :
    f ((1-a)*x+a*y)≤(f x)^(1-a)*(f y)^a := by
  have h1 : 0≤1-a := by linarith
  have hsum : 1-a+a=1 := by ring
  have hh := hf.2.2 hx hy h1 ha hsum
  simp only [smul_eq_mul] at hh
  have hm : (1-a)*x+a*y ∈ Set.Icc (0:ℝ) 1 := by
    simpa only [smul_eq_mul] using hf.2.1 hx hy h1 ha hsum
  have hp := hf.1 _ hm
  have h := Real.exp_le_exp.mpr hh
  rw [Real.exp_log hp,Real.exp_add] at h
  rw [Real.rpow_def_of_pos (hf.1 _ hx),Real.rpow_def_of_pos (hf.1 _ hy)]
  rw [mul_comm (Real.log (f x)) (1-a),mul_comm (Real.log (f y)) a]
  exact h

private theorem left_case (f : ℝ → ℝ) (hf : LogConvex f)
    (x y : ℝ) (hx : 0<x) (hxy : x≤y) (hy : y≤1/2) :
    x^(x/y)*f x+x^2/y*(y*f 1+(1-y)*f 0-f y)≤x^2*f 1+(1-x)^2*f 0 := by
  have hy0 : 0<y := hx.trans_le hxy
  have hx1 : x≤1 := by linarith
  have hy1 : y≤1 := by linarith
  have hf0 := hf.1 0 (by constructor <;> norm_num)
  have hfy := hf.1 y ⟨hy0.le,hy1⟩
  let a := x/y
  have ha : 0≤a := by unfold a; positivity
  have ha1 : a≤1 := (div_le_iff₀ hy0).2 (by linarith)
  have h := log_interp f hf 0 y a (by constructor <;> norm_num) ⟨hy0.le,hy1⟩ ha ha1
  have he : (1-a)*0+a*y=x := by
    simp [a]
    field_simp [hy0.ne']
  rw [he] at h
  have hp := mul_le_mul_of_nonneg_left h (show 0≤x^a by positivity)
  have ham := Real.geom_mean_le_arith_mean2_weighted (w₁:=1-a) (w₂:=a) (p₁:=f 0) (p₂:=x*f y)
    (by linarith) ha hf0.le (by positivity) (by ring)
  rw [Real.mul_rpow hx.le hfy.le] at ham
  have hlocal : x^a*f x≤(1-a)*f 0+a*x*f y := by
    nlinarith only [hp,ham]
  have hi : (1-x)^2-(1-a+x^2/y-x^2)=x*(1-x)*(1/y-2) := by
    dsimp [a]
    field_simp [hy0.ne']
    ring
  have hdiff : 0≤1/y-2 := by
    apply sub_nonneg.mpr
    apply (le_div_iff₀ hy0).2
    linarith
  have hxone : 0≤1-x := by linarith
  have hnon : 0≤x*(1-x)*(1/y-2) := by positivity
  have hmul := mul_nonneg hnon hf0.le
  have hlocal' : x^(x/y)*f x≤(1-x/y)*f 0+x^2/y*f y := by
    have he' : a*x=x^2/y := by dsimp [a]; ring
    rw [← he']
    exact hlocal
  have hc : 0≤((1-x)^2-(1-x/y+x^2/y-x^2))*f 0 := by
    dsimp [a] at hi
    rw [hi]
    exact hmul
  have hj : x^2/y*(y*f 1+(1-y)*f 0-f y)=
      x^2*f 1+(x^2/y-x^2)*f 0-x^2/y*f y := by
    field_simp [hy0.ne']
    ring
  rw [hj]
  nlinarith only [hlocal',hc]

private theorem reflected_log (f : ℝ → ℝ) (hf : LogConvex f) :
    LogConvex (fun u=>f (1-u)) := by
  refine ⟨?_,convex_Icc _ _,?_⟩
  · intro u hu
    exact hf.1 _ ⟨by linarith [hu.2],by linarith [hu.1]⟩
  · intro x hx y hy a b ha hb hab
    have hX : 1-x ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith [hx.2],by linarith [hx.1]⟩
    have hY : 1-y ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith [hy.2],by linarith [hy.1]⟩
    have h := hf.2.2 hX hY ha hb hab
    simp only [smul_eq_mul] at h ⊢
    have he : a*(1-x)+b*(1-y)=1-(a*x+b*y) := by linarith
    rwa [he] at h

theorem solution (f : ℝ → ℝ) (hf : LogConvex f) :
    (∀ x y : ℝ, 0<x → x≤y → y≤1/2 →
       x^(x/y)*f x+x^2/y*(y*f 1+(1-y)*f 0-f y)≤x^2*f 1+(1-x)^2*f 0) ∧
    (∀ x y : ℝ, 1/2<x → x≤y → y≤1 →
      (1-y)^((1-y)/(1-x))*f y+(1-y)^2/(1-x)*(x*f 1+(1-x)*f 0-f x)≤
      y^2*f 1+(1-y)^2*f 0) := by
  refine ⟨left_case f hf,?_⟩
  intro x y hx hxy hy
  by_cases hY : y=1
  · subst y
    simp
  · have hy' : y<1 := lt_of_le_of_ne hy hY
    have h := left_case (fun u=>f (1-u)) (reflected_log f hf) (1-y) (1-x)
      (by linarith) (by linarith) (by linarith)
    simp only [sub_self,sub_zero,sub_sub_cancel] at h
    linarith
#print axioms solution
end LeanMathProofs.Range0151_0200.N0190

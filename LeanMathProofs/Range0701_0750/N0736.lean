import Mathlib.Analysis.Convex.Function
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic
/- C. Schötz, Quadruple inequalities, MIA 27 (2024), Lemma 2,
   pp.816–817, https://files.ele-math.com/articles/mia-27-57.pdf#page=8.
   Only derivative concavity/continuity and the fundamental theorem are needed. -/
namespace LeanMathProofs.Range0701_0750.N0736
open Set MeasureTheory intervalIntegral
private theorem diff (f g : ℝ→ℝ) (hf : ContinuousOn f (Ici 0)) (hg : ContinuousOn g (Ici 0))
    (hd : ∀ t>0,HasDerivAt f (g t) t) (hc : ConcaveOn ℝ (Ici 0) g)
    {x y : ℝ} (hy : 0≤y) (hyx : y≤x) :
    (x-y)/2*(g x+g y)≤f x-f y ∧ f x-f y≤(x-y)*g ((x+y)/2) := by
  rcases eq_or_lt_of_le hyx with h|h
  · subst x; simp
  have sub : Icc y x ⊆ Ici 0 := fun t ht => hy.trans ht.1
  have hgi : IntervalIntegrable g volume y x := (hg.mono sub).intervalIntegrable_of_Icc hyx
  have hgc : ContinuousOn (fun t=>g (x+y-t)) (Icc y x) := by
    apply hg.comp (continuous_const.sub continuous_id).continuousOn
    intro t ht
    change 0 ≤ x+y-t
    linarith [ht.2]
  have hgci : IntervalIntegrable (fun t=>g (x+y-t)) volume y x := hgc.intervalIntegrable_of_Icc hyx
  have he := integral_eq_sub_of_hasDerivAt_of_le hyx (hf.mono sub)
    (fun t ht=>hd t (hy.trans_lt ht.1)) hgi
  have hr : (∫ t in y..x,g (x+y-t)) = ∫ t in y..x,g t := by
    rw [integral_comp_sub_left]
    congr 1 <;> ring
  have hsum : (∫ t in y..x,g t+g (x+y-t)) = 2*(f x-f y) := by
    rw [integral_add hgi hgci,hr,he]; ring
  have hl (t : ℝ) (ht : t∈Icc y x) : g x+g y≤g t+g (x+y-t) := by
    let a := (t-y)/(x-y)
    let b := (x-t)/(x-y)
    have ha : 0≤a := div_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr hyx)
    have hb : 0≤b := div_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hyx)
    have hab : a+b=1 := by dsimp [a,b]; field_simp [sub_ne_zero.mpr h.ne']
    have e1 : a*x+b*y=t := by dsimp [a,b]; field_simp [sub_ne_zero.mpr h.ne']; ring
    have e2 : b*x+a*y=x+y-t := by dsimp [a,b]; field_simp [sub_ne_zero.mpr h.ne']; ring
    have h1 := hc.2 (show x∈Ici 0 from hy.trans hyx) (show y∈Ici 0 from hy) ha hb hab
    have h2 := hc.2 (show x∈Ici 0 from hy.trans hyx) (show y∈Ici 0 from hy) hb ha (by linarith)
    simp only [smul_eq_mul] at h1 h2
    rw [e1] at h1
    rw [e2] at h2
    have H : (a+b)*(g x+g y)=1*(g x+g y) := congrArg (fun v : ℝ=>v*(g x+g y)) hab
    nlinarith
  have hu (t : ℝ) (ht : t∈Icc y x) : g t+g (x+y-t)≤2*g ((x+y)/2) := by
    have h1 := hc.2 (show t∈Ici 0 from sub ht) (show x+y-t∈Ici 0 from hy.trans (by linarith [ht.2]))
      (show (0:ℝ)≤1/2 by norm_num) (show (0:ℝ)≤1/2 by norm_num) (by norm_num)
    simp only [smul_eq_mul] at h1
    rw [show (1/2:ℝ)*t+1/2*(x+y-t)=(x+y)/2 by ring] at h1
    linarith
  have l := integral_mono_on hyx intervalIntegrable_const (hgi.add hgci) hl
  have u := integral_mono_on hyx (hgi.add hgci) intervalIntegrable_const hu
  rw [hsum,intervalIntegral.integral_const,smul_eq_mul] at l u
  constructor <;> nlinarith

theorem solution (f g : ℝ→ℝ) (hf : ContinuousOn f (Ici 0)) (hg : ContinuousOn g (Ici 0))
    (hd : ∀ t>0,HasDerivAt f (g t) t) (hc : ConcaveOn ℝ (Ici 0) g) :
    (∀ x y : ℝ,0≤y→y≤x→(x-y)/2*(g x+g y)≤f x-f y ∧ f x-f y≤(x-y)*g ((x+y)/2)) ∧
    (∀ x y : ℝ,0≤x→0≤y→f (x+y)-f |x-y|≤2*min x y*g (max x y)) := by
  refine ⟨fun x y hy hxy=>diff f g hf hg hd hc hy hxy, ?_⟩
  intro x y hx hy
  rcases le_total x y with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h), min_eq_left h,max_eq_right h]
    have H := (diff f g hf hg hd hc (show 0≤-(x-y) by linarith) (show -(x-y)≤x+y by linarith)).2
    rw [show (x+y-(-(x-y)))=2*x by ring, show (x+y+(-(x-y)))/2=y by ring] at H
    exact H
  · rw [abs_of_nonneg (sub_nonneg.mpr h),min_eq_right h,max_eq_left h]
    have H := (diff f g hf hg hd hc (show 0≤x-y by linarith) (show x-y≤x+y by linarith)).2
    rw [show (x+y-(x-y))=2*y by ring,show (x+y+(x-y))/2=x by ring] at H
    exact H
#print axioms solution
end LeanMathProofs.Range0701_0750.N0736

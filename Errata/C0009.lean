import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic
import LeanMathProofs.Range0451_0500.N0451
/- Bošnjak, Krnić, Moradi, Sababheh, DOI 10.7153/mia-2024-27-32,
   Corollary 1 (11)–(12), p.475. The derivative interval must cover 0 and a+b.
   Exact counterexample and corrected sufficient condition, no novelty claim. -/
namespace LeanMathProofs.Corrections.C0009
open Set
noncomputable def f (x : ℝ) := x^6

theorem hypotheses :
    ConvexOn ℝ (Ici 0) f ∧ (∀ x : ℝ, HasDerivAt f (6*x^5) x) ∧ f 0=0 ∧
    IsGreatest ((fun t : ℝ=>|6*t^5|) '' Icc 1 2) 192 := by
  refine ⟨convexOn_pow 6,?_,by norm_num [f],?_⟩
  · intro x
    unfold f
    convert (hasDerivAt_id x).pow 6 using 1
    norm_num
  · refine ⟨⟨2,by norm_num,by norm_num⟩,?_⟩
    rintro z ⟨t,ht,rfl⟩
    have ht0 : 0≤t := (by norm_num : (0:ℝ)≤1).trans ht.1
    change |6*t^5|≤192
    rw [abs_of_nonneg (by positivity)]
    have hh := pow_le_pow_left₀ ht0 ht.2 5
    norm_num at hh
    linarith

theorem eq11_counterexample :
    4*(192:ℝ)*1*2/(1+2) < f (1+2)-f 1-f 2 := by norm_num [f]

theorem eq12_counterexample :
    4*(192:ℝ)*1*2/(1+2)-f (1+2)+f 1+f 2 <
      abs (abs ((1:ℝ)/(1+2)*f (1+2)-f 1)-
           abs ((2:ℝ)/(1+2)*f (1+2)-f 2)) := by norm_num [f]

private theorem clip_nonexpansive (x y K : ℝ) : |min x K-min y K|≤|x-y| := by
  rcases le_total x y with h|h
  · have hm := min_le_min_right K h
    rw [abs_of_nonpos (sub_nonpos.mpr h),abs_of_nonpos (sub_nonpos.mpr hm)]
    rcases le_total y K with hy|hy
    · rw [min_eq_left (h.trans hy),min_eq_left hy]
    · rcases le_total x K with hx|hx
      · rw [min_eq_left hx,min_eq_right hy]; linarith
      · rw [min_eq_right hx,min_eq_right hy]; linarith
  · have hm := min_le_min_right K h
    rw [abs_of_nonneg (sub_nonneg.mpr h),abs_of_nonneg (sub_nonneg.mpr hm)]
    rcases le_total x K with hx|hx
    · rw [min_eq_left (h.trans hx),min_eq_left hx]
    · rcases le_total y K with hy|hy
      · rw [min_eq_left hy,min_eq_right hx]; linarith
      · rw [min_eq_right hy,min_eq_right hx]; linarith

theorem corrected {g d : ℝ→ℝ} {L a b : ℝ}
    (ha : 0<a) (hb : 0<b) (hL : 0≤L)
    (hg : ConvexOn ℝ (Icc 0 (a+b)) g) (h0 : g 0=0)
    (hd : ∀ x∈Icc 0 (a+b), HasDerivWithinAt g (d x) (Icc 0 (a+b)) x)
    (hbound : ∀ x∈Icc 0 (a+b), |d x|≤L) :
    0≤g (a+b)-g a-g b ∧ g (a+b)-g a-g b≤4*L*a*b/(a+b) ∧
    abs (abs (a/(a+b)*g (a+b)-g a)-
         abs (b/(a+b)*g (a+b)-g b))≤4*L*a*b/(a+b)-g (a+b)+g a+g b := by
  have hs : 0<a+b := by positivity
  let G (x : ℝ) := g (min x (a+b))
  have hLip (x : ℝ) (hx : 0≤x) (y : ℝ) (hy : 0≤y) : |G x-G y|≤L*|x-y| := by
    have hx' : min x (a+b)∈Icc 0 (a+b) := ⟨le_min hx hs.le,min_le_right _ _⟩
    have hy' : min y (a+b)∈Icc 0 (a+b) := ⟨le_min hy hs.le,min_le_right _ _⟩
    have H := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd
      (fun z hz=>by rw [Real.norm_eq_abs]; exact hbound z hz) (convex_Icc _ _) hy' hx'
    exact (by simpa [G,Real.norm_eq_abs] using H : |G x-G y|≤L*|min x (a+b)-min y (a+b)|).trans
      (mul_le_mul_of_nonneg_left (clip_nonexpansive x y (a+b)) hL)
  have H := LeanMathProofs.Range0451_0500.N0451.solution hL hLip (show G 0=0 by simp [G,min_eq_left hs.le,h0]) ha.le hb.le hs.ne'
  simp only [G,min_self,min_eq_left (show a≤a+b by linarith),min_eq_left (show b≤a+b by linarith)] at H
  have hw1 : 0≤a/(a+b) := by positivity
  have hw2 : 0≤b/(a+b) := by positivity
  have hsum : a/(a+b)+b/(a+b)=1 := by field_simp
  have H1 := hg.2 (Set.left_mem_Icc.mpr hs.le) (Set.right_mem_Icc.mpr hs.le) hw2 hw1 (by linarith : b/(a+b)+a/(a+b)=1)
  have H2 := hg.2 (Set.left_mem_Icc.mpr hs.le) (Set.right_mem_Icc.mpr hs.le) hw1 hw2 hsum
  simp only [smul_eq_mul,h0,mul_zero,zero_add,div_mul_cancel₀ _ hs.ne'] at H1 H2
  have hfac : a/(a+b)*g (a+b)+b/(a+b)*g (a+b)=g (a+b) := by rw [← add_mul,hsum,one_mul]
  have hgap : 0≤g (a+b)-g a-g b := by linarith
  rw [abs_of_nonneg hgap] at H
  have hnon : 0≤abs (abs (a/(a+b)*g (a+b)-g a)-abs (b/(a+b)*g (a+b)-g b)) := abs_nonneg _
  exact ⟨hgap,by linarith,by linarith⟩
#print axioms hypotheses
#print axioms eq11_counterexample
#print axioms eq12_counterexample
#print axioms corrected
end LeanMathProofs.Corrections.C0009

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Tactic
/- DOI 10.7153/jmi-2026-20-03, Theorem 2.1 and Proposition 2.1, pp.33–34. -/
namespace LeanMathProofs.Range0451_0500.N0480
open Set Finset
open scoped BigOperators
private theorem tangent {f : ℝ→ℝ} {S : Set ℝ} (hf : ConvexOn ℝ S f)
    {a b d : ℝ} (ha : a∈S) (hb : b∈S) (hd : HasDerivWithinAt f d S a) :
    f a+d*(b-a)≤f b := by
  rcases lt_trichotomy a b with h|rfl|h
  · have H := hf.le_slope_of_hasDerivWithinAt ha hb h hd
    rw [slope_def_field] at H
    have H' := (le_div_iff₀ (sub_pos.mpr h)).mp H
    linarith
  · simp
  · have H := hf.slope_le_of_hasDerivWithinAt hb ha h hd
    rw [slope_def_field] at H
    have H' := (div_le_iff₀ (sub_pos.mpr h)).mp H
    linarith

private theorem reflected_pair {f : ℝ→ℝ} {a b x : ℝ} (hf : ConvexOn ℝ (Icc a b) f)
    (hx : x∈Icc a b) : f x+f (a+b-x)≤f a+f b := by
  by_cases h : a=b
  · have he : x=a := by linarith [hx.1,hx.2]
    subst b; subst x; simp
  · have hab : a<b := lt_of_le_of_ne (hx.1.trans hx.2) h
    let u := (x-a)/(b-a)
    have hu : 0≤u := div_nonneg (sub_nonneg.mpr hx.1) (by linarith)
    have huv : u≤1 := (div_le_iff₀ (by linarith : 0<b-a)).mpr (by linarith [hx.2])
    have h1 := hf.2 (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) (sub_nonneg.mpr huv) hu (by ring : 1-u+u=1)
    have h2 := hf.2 (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hu (sub_nonneg.mpr huv) (by ring : u+(1-u)=1)
    simp only [smul_eq_mul] at h1 h2
    have harg1 : (1-u)*a+u*b=x := by dsimp [u]; field_simp [sub_ne_zero.mpr hab.ne']; ring
    have harg2 : u*a+(1-u)*b=a+b-x := by dsimp [u]; field_simp [sub_ne_zero.mpr hab.ne']; ring
    rw [harg1] at h1
    rw [harg2] at h2
    linarith

theorem solution {ι : Type*} [Fintype ι] (w x : ι→ℝ) {f : ℝ→ℝ} {a b d : ℝ}
    (hab : a≤b) (hf : ConvexOn ℝ (Icc a b) f) (hd : HasDerivWithinAt f d (Icc a b) a)
    (hx : ∀ i,x i∈Icc a b) (hw : ∀ i,0≤w i) (hws : ∑ i,w i=1) :
    f a+(b-(∑ i,w i*x i))*d ≤ f (a+b-(∑ i,w i*x i)) ∧
      f (a+b-(∑ i,w i*x i))≤f a+f b-(∑ i,w i*f (x i)) := by
  let y := ∑ i,w i*x i
  have hl := sum_le_sum (s := (univ : Finset ι)) (fun i _ => mul_le_mul_of_nonneg_left (hx i).1 (hw i))
  have hr := sum_le_sum (s := (univ : Finset ι)) (fun i _ => mul_le_mul_of_nonneg_left (hx i).2 (hw i))
  rw [← sum_mul,hws,one_mul] at hl hr
  have hy : y∈Icc a b := ⟨hl,hr⟩
  have hxy : a+b-y∈Icc a b := by constructor <;> linarith [hy.1,hy.2]
  have H := tangent hf (left_mem_Icc.mpr hab) hxy hd
  have hJ := hf.map_sum_le (t := (univ : Finset ι)) (w := w) (p := fun i => a+b-x i)
    (fun i _=>hw i) hws (fun i _=>by change a≤a+b-x i ∧ a+b-x i≤b; constructor <;> linarith [(hx i).1,(hx i).2])
  simp only [smul_eq_mul,mul_sub,sum_sub_distrib,← sum_mul,hws,one_mul] at hJ
  have hpair := sum_le_sum (s := (univ : Finset ι)) (fun i _ => mul_le_mul_of_nonneg_left (reflected_pair hf (hx i)) (hw i))
  simp only [mul_add,sum_add_distrib,← sum_mul,hws,one_mul] at hpair
  constructor <;> dsimp [y] at * <;> linarith

theorem reflected_midpoints {f : ℝ→ℝ} {a b x d : ℝ}
    (hf : ConvexOn ℝ (Icc a b) f) (hx : x∈Icc a b) (hd : HasDerivWithinAt f d (Icc a b) a) :
    d*(b-a)/2+f a ≤ f ((a+x)/2)+f (a+(b-x)/2)-f a ∧
    f ((a+x)/2)+f (a+(b-x)/2)-f a ≤ (f x+f (a+b-x))/2 ∧
    (f x+f (a+b-x))/2 ≤ (f a+f b)/2 := by
  have hab := hx.1.trans hx.2
  have ha : a∈Icc a b := left_mem_Icc.mpr hab
  have hm1 : (a+x)/2∈Icc a b := by constructor <;> linarith [hx.1,hx.2]
  have hm2 : a+(b-x)/2∈Icc a b := by constructor <;> linarith [hx.1,hx.2]
  have hx2 : a+b-x∈Icc a b := by constructor <;> linarith [hx.1,hx.2]
  have t1 := tangent hf ha hm1 hd
  have t2 := tangent hf ha hm2 hd
  have j1 := hf.2 ha hx (by norm_num : 0≤(1/2:ℝ)) (by norm_num : 0≤(1/2:ℝ)) (by norm_num)
  have j2 := hf.2 ha hx2 (by norm_num : 0≤(1/2:ℝ)) (by norm_num : 0≤(1/2:ℝ)) (by norm_num)
  simp only [smul_eq_mul] at j1 j2
  rw [show (1/2:ℝ)*a+(1/2)*x=(a+x)/2 by ring] at j1
  rw [show (1/2:ℝ)*a+(1/2)*(a+b-x)=a+(b-x)/2 by ring] at j2
  have hp := reflected_pair hf hx
  exact ⟨by linarith,by linarith,by linarith⟩
#print axioms solution
#print axioms reflected_midpoints
end LeanMathProofs.Range0451_0500.N0480

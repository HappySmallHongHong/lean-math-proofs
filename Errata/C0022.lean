import Mathlib.Analysis.Convex.Slope
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Analysis.Convex.Mul
open MeasureTheory Set intervalIntegral
/- Furuichi–Minculete–Moradi JMI17 (2023) Theorem2.17 pp790–791,
 DOI 10.7153/jmi-2023-17-50. Weighted integrated upper chord gap. -/
namespace LeanMathProofs.Corrections.C0022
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

def mix (a b t:ℝ):ℝ := (1-t)*a+t*b
private theorem mix_mem {I:Set ℝ} (hI:Convex ℝ I) {x y t:ℝ} (hx:x∈I) (hy:y∈I)
    (ht:t∈Icc (0:ℝ) 1):mix x y t∈I:=by
  simpa [mix,smul_eq_mul] using hI hx hy (sub_nonneg.mpr ht.2) ht.1 (by ring:1-t+t=1)
noncomputable def P (f:ℝ→ℝ) (a b ν l:ℝ):ℝ:=f (mix a b (ν*l))
noncomputable def Q (f:ℝ→ℝ) (a b ν l:ℝ):ℝ:=f (mix b a ((1-ν)*l))
noncomputable def W (f:ℝ→ℝ) (a b ν l:ℝ):ℝ:=mix (P f a b ν l) (Q f a b ν l) ν
noncomputable def C (f:ℝ→ℝ) (a b ν:ℝ):ℝ:=
  mix (∫ l in (0:ℝ)..1,P f a b ν l) (∫ l in (0:ℝ)..1,Q f a b ν l) ν
private theorem mean_integral (f:ℝ→ℝ) (a b ν:ℝ)
    (hp:IntervalIntegrable (P f a b ν) volume 0 1)
    (hq:IntervalIntegrable (Q f a b ν) volume 0 1) :
    (∫ l in (0:ℝ)..1,W f a b ν l)=C f a b ν:=by
  unfold W C mix
  rw [intervalIntegral.integral_add (hp.const_mul _) (hq.const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]

def Rmin (ν l:ℝ):ℝ:=mix (min (ν*l) (1-ν*l)) (min ((1-ν)*l) (1-(1-ν)*l)) ν
def Rmax (ν l:ℝ):ℝ:=mix (max (ν*l) (1-ν*l)) (max ((1-ν)*l) (1-(1-ν)*l)) ν
private theorem source_bound (I:Set ℝ) (f:ℝ→ℝ) (hf:ConvexOn ℝ I f) (a b ν:ℝ)
    (ha:a∈I) (hb:b∈I) (hν:ν∈Icc (0:ℝ) 1)
    (hp:IntervalIntegrable (P f a b ν) volume 0 1)
    (hq:IntervalIntegrable (Q f a b ν) volume 0 1) :
    2*(∫ l in (0:ℝ)..1,Rmin ν l)*gap f a b (1/2)≤chord f a b ν-C f a b ν ∧
    chord f a b ν-C f a b ν≤2*(∫ l in (0:ℝ)..1,Rmax ν l)*gap f a b (1/2) := by
  have hW:IntervalIntegrable (W f a b ν) volume 0 1:=(hp.const_mul _).add (hq.const_mul _)
  have hD:IntervalIntegrable (fun l=>chord f a b ν-W f a b ν l) volume 0 1:=
    intervalIntegrable_const.sub hW
  have hm:IntervalIntegrable (Rmin ν) volume 0 1:=by
    apply Continuous.intervalIntegrable
    unfold Rmin mix
    fun_prop
  have hM:IntervalIntegrable (Rmax ν) volume 0 1:=by
    apply Continuous.intervalIntegrable
    unfold Rmax mix
    fun_prop
  have point (l:ℝ) (hl:l∈Icc (0:ℝ) 1):
      2*Rmin ν l*gap f a b (1/2)≤chord f a b ν-W f a b ν l ∧
      chord f a b ν-W f a b ν l≤2*Rmax ν l*gap f a b (1/2):=by
    have h1:ν*l∈Icc (0:ℝ) 1:=⟨mul_nonneg hν.1 hl.1,by nlinarith [mul_nonneg hν.1 (sub_nonneg.mpr hl.2),hν.2]⟩
    have h2:(1-ν)*l∈Icc (0:ℝ) 1:=⟨mul_nonneg (sub_nonneg.mpr hν.2) hl.1,
      by nlinarith [mul_nonneg (sub_nonneg.mpr hν.2) (sub_nonneg.mpr hl.2),hν.1]⟩
    have H:=bounds I f hf a b ha hb (ν*l) h1.1 h1.2
    have K:=bounds I f hf b a hb ha ((1-ν)*l) h2.1 h2.2
    have E:gap f b a (1/2)=gap f a b (1/2):=by
      unfold gap chord
      rw [show (1-(1/2:ℝ))*b+(1/2:ℝ)*a=(1-(1/2:ℝ))*a+(1/2:ℝ)*b by ring]
      ring
    rw [E] at K
    have H1:=mul_le_mul_of_nonneg_left H.1 (sub_nonneg.mpr hν.2)
    have H2:=mul_le_mul_of_nonneg_left H.2 (sub_nonneg.mpr hν.2)
    have K1:=mul_le_mul_of_nonneg_left K.1 hν.1
    have K2:=mul_le_mul_of_nonneg_left K.2 hν.1
    unfold Rmin Rmax W P Q mix gap chord at *
    constructor <;> nlinarith only [H1,H2,K1,K2]
  have L:=intervalIntegral.integral_mono_on (by norm_num:(0:ℝ)≤1)
    ((hm.const_mul (2*gap f a b (1/2)))) hD
    (fun l hl=>by simpa only [mul_assoc,mul_left_comm,mul_comm] using (point l hl).1)
  have U:=intervalIntegral.integral_mono_on (by norm_num:(0:ℝ)≤1) hD
    ((hM.const_mul (2*gap f a b (1/2))))
    (fun l hl=>by simpa only [mul_assoc,mul_left_comm,mul_comm] using (point l hl).2)
  have ID:(∫ l in (0:ℝ)..1,chord f a b ν-W f a b ν l)=chord f a b ν-C f a b ν:=by
    rw [intervalIntegral.integral_sub intervalIntegrable_const hW,mean_integral f a b ν hp hq,intervalIntegral.integral_const]
    norm_num
  rw [intervalIntegral.integral_const_mul,ID] at L
  rw [intervalIntegral.integral_const_mul,ID] at U
  exact ⟨by nlinarith only [L],by nlinarith only [U]⟩

theorem corrected_uniform (I:Set ℝ) (f:ℝ→ℝ) (hf:ConvexOn ℝ I f) (a b ν:ℝ)
    (ha:a∈I) (hb:b∈I) (hν:ν∈Icc (0:ℝ) 1)
    (hp:IntervalIntegrable (P f a b ν) volume 0 1)
    (hq:IntervalIntegrable (Q f a b ν) volume 0 1) :
    0≤chord f a b ν-C f a b ν ∧
    chord f a b ν-C f a b ν≤2*gap f a b (1/2) := by
  have H:=source_bound I f hf a b ν ha hb hν hp hq
  have D:0≤gap f a b (1/2):=by
    have HH:=hf.2 ha hb (show 0≤(1/2:ℝ) by norm_num) (show 0≤(1/2:ℝ) by norm_num) (by norm_num:(1/2:ℝ)+1/2=1)
    simp only [smul_eq_mul] at HH
    unfold gap chord
    convert sub_nonneg.mpr HH using 1; ring
  have hm:IntervalIntegrable (Rmin ν) volume 0 1:=by
    apply Continuous.intervalIntegrable
    unfold Rmin mix
    fun_prop
  have hM:IntervalIntegrable (Rmax ν) volume 0 1:=by
    apply Continuous.intervalIntegrable
    unfold Rmax mix
    fun_prop
  have ML:0≤∫ l in (0:ℝ)..1,Rmin ν l:=by
    apply intervalIntegral.integral_nonneg (by norm_num)
    intro l hl
    have A:0≤ν*l:=mul_nonneg hν.1 hl.1
    have B:0≤(1-ν)*l:=mul_nonneg (sub_nonneg.mpr hν.2) hl.1
    have AA:0≤1-ν*l:=by nlinarith [mul_nonneg hν.1 (sub_nonneg.mpr hl.2),hν.2]
    have BB:0≤1-(1-ν)*l:=by nlinarith [mul_nonneg (sub_nonneg.mpr hν.2) (sub_nonneg.mpr hl.2),hν.1]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hν.2) (le_min A AA)) (mul_nonneg hν.1 (le_min B BB))
  have MU:(∫ l in (0:ℝ)..1,Rmax ν l)≤1:=by
    have K:=intervalIntegral.integral_mono_on (by norm_num:(0:ℝ)≤1) hM
      (_root_.intervalIntegrable_const (c:=1)) (fun l hl=>show Rmax ν l≤1 by
      have A:ν*l≤1:=by nlinarith [mul_nonneg hν.1 (sub_nonneg.mpr hl.2),hν.2]
      have B:(1-ν)*l≤1:=by nlinarith [mul_nonneg (sub_nonneg.mpr hν.2) (sub_nonneg.mpr hl.2),hν.1]
      have AA:1-ν*l≤1:=by nlinarith [mul_nonneg hν.1 hl.1]
      have BB:1-(1-ν)*l≤1:=by nlinarith [mul_nonneg (sub_nonneg.mpr hν.2) hl.1]
      unfold Rmax mix
      have E:=mul_le_mul_of_nonneg_left (max_le A AA) (sub_nonneg.mpr hν.2)
      have F:=mul_le_mul_of_nonneg_left (max_le B BB) hν.1
      linarith)
    simpa using K
  constructor
  · exact (mul_nonneg (mul_nonneg (by norm_num) ML) D).trans H.1
  · exact H.2.trans (by nlinarith [mul_nonneg (sub_nonneg.mpr MU) D])

private theorem quadratic_convex : ConvexOn ℝ (Icc (0:ℝ) 1) (fun x=>x^2) :=
  (convexOn_pow 2).subset (fun _ h=>h.1) (convex_Icc _ _)
theorem lower_counterexample :
    ConvexOn ℝ (Icc (0:ℝ) 1) (fun x=>x^2) ∧
    chord (fun x=>x^2) 0 1 (1/10)-C (fun x=>x^2) 0 1 (1/10) <
      (1/2)*gap (fun x=>x^2) 0 1 (1/2) := by
  refine ⟨quadratic_convex,?_⟩
  have hp:(∫ l in (0:ℝ)..1,P (fun x=>x^2) 0 1 (1/10) l)=1/300:=by
    have E:P (fun x=>x^2) 0 1 (1/10)=fun l=>(1/100:ℝ)*l^2:=by funext l;unfold P mix;ring
    rw [E,intervalIntegral.integral_const_mul,integral_pow]
    norm_num
  have hq:(∫ l in (0:ℝ)..1,Q (fun x=>x^2) 0 1 (1/10) l)=37/100:=by
    have E:Q (fun x=>x^2) 0 1 (1/10)=fun l=>(1:ℝ)-(9/5)*l+(81/100)*l^2:=by funext l;unfold Q mix;ring
    rw [E]
    have H1:IntervalIntegrable (fun l:ℝ=>1-(9/5)*l) volume 0 1:=(by fun_prop:Continuous (fun l:ℝ=>1-(9/5)*l)).intervalIntegrable _ _
    have H2:IntervalIntegrable (fun l:ℝ=>(81/100)*l^2) volume 0 1:=(by fun_prop:Continuous (fun l:ℝ=>(81/100)*l^2)).intervalIntegrable _ _
    have H3:IntervalIntegrable (fun l:ℝ=>(9/5)*l) volume 0 1:=(by fun_prop:Continuous (fun l:ℝ=>(9/5)*l)).intervalIntegrable _ _
    rw [intervalIntegral.integral_add H1 H2,intervalIntegral.integral_sub intervalIntegrable_const H3,
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,integral_id,integral_pow]
    norm_num
  unfold C
  rw [hp,hq]
  norm_num [chord,gap,mix]

noncomputable def spike (x:ℝ):ℝ:=if x=0 then 1 else 0
private theorem spike_convex : ConvexOn ℝ (Icc (0:ℝ) 1) spike :=by
  refine ⟨convex_Icc _ _,?_⟩
  intro x hx y hy a b ha hb hab
  simp only [smul_eq_mul]
  by_cases h:a*x+b*y=0
  · have hax:a*x=0:=by nlinarith [mul_nonneg ha hx.1,mul_nonneg hb hy.1]
    have hby:b*y=0:=by nlinarith [mul_nonneg ha hx.1,mul_nonneg hb hy.1]
    rcases mul_eq_zero.mp hax with hA|hX <;> rcases mul_eq_zero.mp hby with hB|hY
    · simp [hA,hB] at hab
    · simp [h,spike,hA,hY] at hab ⊢
      linarith
    · simp [h,spike,hB,hX] at hab ⊢
      linarith
    · simp [h,spike,hX,hY,hab]
  · have H:∀ x:ℝ,0≤spike x:=by intro t;unfold spike;split <;> norm_num
    rw [spike,if_neg h]
    exact add_nonneg (mul_nonneg ha (H x)) (mul_nonneg hb (H y))
theorem upper_counterexample :
    ConvexOn ℝ (Icc (0:ℝ) 1) spike ∧
    (3/2)*gap spike 0 1 (1/2) < chord spike 0 1 (1/10)-C spike 0 1 (1/10) := by
  -- The midpoint argument is 1/2 (fixed) for Corollary 2.18.
  refine ⟨spike_convex,?_⟩
  have hp:(∫ l in (0:ℝ)..1,P spike 0 1 (1/10) l)=0:=by
    have H : (∫ l in (0:ℝ)..1,P spike 0 1 (1/10) l)=∫ _l in (0:ℝ)..1,(0:ℝ):=by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [] with l hl
      rw [uIoc_of_le (by norm_num:(0:ℝ)≤1)] at hl
      unfold P mix spike
      rw [if_neg (by nlinarith [hl.1])]
    simpa using H
  have hq:(∫ l in (0:ℝ)..1,Q spike 0 1 (1/10) l)=0:=by
    have H : (∫ l in (0:ℝ)..1,Q spike 0 1 (1/10) l)=∫ _l in (0:ℝ)..1,(0:ℝ):=by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [] with l hl
      rw [uIoc_of_le (by norm_num:(0:ℝ)≤1)] at hl
      unfold Q mix spike
      rw [if_neg (by nlinarith [hl.2])]
    simpa using H
  unfold C
  rw [hp,hq]
  norm_num [chord,gap,mix,spike]

private theorem shift_convex (f:ℝ→ℝ) (hf:ConvexOn ℝ (Icc (0:ℝ) 1) f) :
    ConvexOn ℝ (Icc (1:ℝ) 2) (fun x=>f (x-1)):=by
  refine ⟨convex_Icc _ _,?_⟩
  intro x hx y hy a b ha hb hab
  have H:=hf.2 (show x-1∈Icc (0:ℝ) 1 from ⟨by linarith [hx.1],by linarith [hx.2]⟩)
    (show y-1∈Icc (0:ℝ) 1 from ⟨by linarith [hy.1],by linarith [hy.2]⟩) ha hb hab
  simp only [smul_eq_mul] at H ⊢
  rw [show a*(x-1)+b*(y-1)=a*x+b*y-1 by linarith] at H
  exact H
private theorem shift_gap (f:ℝ→ℝ) (ν:ℝ):
    gap (fun x=>f (x-1)) 1 2 ν=gap f 0 1 ν:=by
  unfold gap chord
  congr 1 <;> ring_nf
private theorem shift_diff (f:ℝ→ℝ) (ν:ℝ):
    chord (fun x=>f (x-1)) 1 2 ν-C (fun x=>f (x-1)) 1 2 ν=chord f 0 1 ν-C f 0 1 ν:=by
  have E:P (fun x=>f (x-1)) 1 2 ν=P f 0 1 ν:=by funext l;unfold P mix;ring_nf
  have F:Q (fun x=>f (x-1)) 1 2 ν=Q f 0 1 ν:=by funext l;unfold Q mix;ring_nf
  have G:chord (fun x=>f (x-1)) 1 2 ν=chord f 0 1 ν:=by unfold chord;norm_num
  unfold C
  rw [G,E,F]
theorem positive_interval_lower_counterexample :
    ConvexOn ℝ (Icc (1:ℝ) 2) (fun x=>(x-1)^2) ∧
    chord (fun x=>(x-1)^2) 1 2 (1/10)-C (fun x=>(x-1)^2) 1 2 (1/10) <
      (1/2)*gap (fun x=>(x-1)^2) 1 2 (1/2):=by
  refine ⟨shift_convex (fun x=>x^2) quadratic_convex,?_⟩
  rw [shift_diff (fun t:ℝ=>t^2) (1/10),shift_gap (fun t:ℝ=>t^2) (1/2)]
  exact lower_counterexample.2
theorem positive_interval_upper_counterexample :
    ConvexOn ℝ (Icc (1:ℝ) 2) (fun x=>spike (x-1)) ∧
    (3/2)*gap (fun x=>spike (x-1)) 1 2 (1/2) <
      chord (fun x=>spike (x-1)) 1 2 (1/10)-C (fun x=>spike (x-1)) 1 2 (1/10):=by
  refine ⟨shift_convex spike spike_convex,?_⟩
  rw [shift_gap,shift_diff]
  exact upper_counterexample.2
#print axioms positive_interval_lower_counterexample
#print axioms positive_interval_upper_counterexample
#print axioms corrected_uniform
#print axioms lower_counterexample
#print axioms upper_counterexample
end LeanMathProofs.Corrections.C0022

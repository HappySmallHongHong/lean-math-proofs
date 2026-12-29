import Mathlib.Analysis.Convex.Slope
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic
open MeasureTheory Set intervalIntegral
/- Furuichi–Minculete–Moradi, JMI17 (2023), Theorem 2.11 pp787–788,
 DOI 10.7153/jmi-2023-17-50. Exact weighted integral midpoint-gap bounds.
 Scalar gap comparison supporting lemma was independently verified
 in numbered module N0855 (RenConvexTransformMidpointGap); here the target is the two integrated inequalities.
 Integrability assumptions explicitly express existence of the source integrals. -/
namespace LeanMathProofs.Range1051_1100.N1064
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
noncomputable def M (f:ℝ→ℝ) (a b ν l:ℝ):ℝ:=
  mix (P f a b ν l) (Q f a b ν l) (1/2)-f (mix a b ((1+l*(2*ν-1))/2))
noncomputable def C (f:ℝ→ℝ) (a b ν:ℝ):ℝ:=
  mix (∫ l in (0:ℝ)..1,P f a b ν l) (∫ l in (0:ℝ)..1,Q f a b ν l) ν
private theorem mean_integral (f:ℝ→ℝ) (a b ν:ℝ)
    (hp:IntervalIntegrable (P f a b ν) volume 0 1)
    (hq:IntervalIntegrable (Q f a b ν) volume 0 1) :
    (∫ l in (0:ℝ)..1,W f a b ν l)=C f a b ν:=by
  unfold W C mix
  rw [intervalIntegral.integral_add (hp.const_mul _) (hq.const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul]

theorem solution (I:Set ℝ) (f:ℝ→ℝ) (hf:ConvexOn ℝ I f) (a b ν:ℝ)
    (ha:a∈I) (hb:b∈I) (hν:ν∈Icc (0:ℝ) 1)
    (hp:IntervalIntegrable (P f a b ν) volume 0 1)
    (hq:IntervalIntegrable (Q f a b ν) volume 0 1)
    (hm:IntervalIntegrable (M f a b ν) volume 0 1) :
    2*min ν (1-ν)*(∫ l in (0:ℝ)..1,M f a b ν l)≤ C f a b ν-f (mix a b ν) ∧
    C f a b ν-f (mix a b ν)≤2*max ν (1-ν)*(∫ l in (0:ℝ)..1,M f a b ν l) := by
  have hW:IntervalIntegrable (W f a b ν) volume 0 1:=(hp.const_mul _).add (hq.const_mul _)
  have hD:IntervalIntegrable (fun l=>W f a b ν l-f (mix a b ν)) volume 0 1:=
    hW.sub (intervalIntegrable_const)
  have point (l:ℝ) (hl:l∈Icc (0:ℝ) 1):
      2*min ν (1-ν)*M f a b ν l≤W f a b ν l-f (mix a b ν) ∧
      W f a b ν l-f (mix a b ν)≤2*max ν (1-ν)*M f a b ν l:=by
    have h1:ν*l∈Icc (0:ℝ) 1:=⟨mul_nonneg hν.1 hl.1,by nlinarith [mul_nonneg hν.1 (sub_nonneg.mpr hl.2),hν.2]⟩
    have h2:(1-ν)*l∈Icc (0:ℝ) 1:=⟨mul_nonneg (sub_nonneg.mpr hν.2) hl.1,
      by nlinarith [mul_nonneg (sub_nonneg.mpr hν.2) (sub_nonneg.mpr hl.2),hν.1]⟩
    have H:=bounds I f hf (mix a b (ν*l)) (mix b a ((1-ν)*l))
      (mix_mem hf.1 ha hb h1) (mix_mem hf.1 hb ha h2) ν hν.1 hν.2
    have E:mix (mix a b (ν*l)) (mix b a ((1-ν)*l)) ν=mix a b ν:=by unfold mix;ring
    have F:mix (mix a b (ν*l)) (mix b a ((1-ν)*l)) (1/2)=mix a b ((1+l*(2*ν-1))/2):=by unfold mix;ring
    unfold gap chord at H
    change 2*min ν (1-ν)*(mix (f (mix a b (ν*l))) (f (mix b a ((1-ν)*l))) (1/2)-f (mix a b ((1+l*(2*ν-1))/2)))≤
        mix (f (mix a b (ν*l))) (f (mix b a ((1-ν)*l))) ν-f (mix a b ν) ∧
      mix (f (mix a b (ν*l))) (f (mix b a ((1-ν)*l))) ν-f (mix a b ν)≤
        2*max ν (1-ν)*(mix (f (mix a b (ν*l))) (f (mix b a ((1-ν)*l))) (1/2)-f (mix a b ((1+l*(2*ν-1))/2)))
    change 2*min ν (1-ν)*(mix (f (mix a b (ν*l))) (f (mix b a ((1-ν)*l))) (1/2)-f (mix (mix a b (ν*l)) (mix b a ((1-ν)*l)) (1/2)))≤
      mix (f (mix a b (ν*l))) (f (mix b a ((1-ν)*l))) ν-f (mix (mix a b (ν*l)) (mix b a ((1-ν)*l)) ν) ∧ _≤_ at H
    constructor
    · rw [E,F] at H
      exact H.1
    · have E':(1-ν)*mix a b (ν*l)+ν*mix b a ((1-ν)*l)=mix a b ν:=E
      have F':(1-(1/2:ℝ))*mix a b (ν*l)+(1/2:ℝ)*mix b a ((1-ν)*l)=mix a b ((1+l*(2*ν-1))/2):=F
      have HH:=H.2
      rw [E',F'] at HH
      exact HH
  have L:=intervalIntegral.integral_mono_on (by norm_num:(0:ℝ)≤1) (hm.const_mul (2*min ν (1-ν))) hD (fun l hl=>(point l hl).1)
  have U:=intervalIntegral.integral_mono_on (by norm_num:(0:ℝ)≤1) hD (hm.const_mul (2*max ν (1-ν))) (fun l hl=>(point l hl).2)
  have ID:(∫ l in (0:ℝ)..1,W f a b ν l-f (mix a b ν))=C f a b ν-f (mix a b ν):=by
    rw [intervalIntegral.integral_sub hW intervalIntegrable_const,mean_integral f a b ν hp hq,intervalIntegral.integral_const]
    norm_num
  rw [intervalIntegral.integral_const_mul,ID] at L
  rw [intervalIntegral.integral_const_mul,ID] at U
  exact ⟨L,U⟩
#print axioms solution
end LeanMathProofs.Range1051_1100.N1064

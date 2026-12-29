import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic
/- Dragomir–Garayev JMI20 (2026) Proposition1, pp897–899,
 DOI 10.7153/jmi-2026-20-53, Eqs(4.1)–(4.3).
 Weighted Euclidean numerical radius as supremum over the family of
 complex evaluations, and normalized integral in affine coordinate. -/
namespace LeanMathProofs.Range1101_1150.N1120
open Real Set MeasureTheory intervalIntegral
def mix (u v t:ℝ):ℝ:=(1-t)*u+t*v
noncomputable def value {ι:Type*} (A B:ι→ℂ) (t:ℝ) (i:ι):ℝ:=sqrt ((1-t)*‖A i‖^2+t*‖B i‖^2)
private theorem sqrt_sum (a b:ℝ) (ha:0≤a) (hb:0≤b):sqrt (a+b)≤sqrt a+sqrt b:=by
  have H:=sq_sqrt (add_nonneg ha hb)
  have H1:=sq_sqrt ha
  have H2:=sq_sqrt hb
  nlinarith [sqrt_nonneg a,sqrt_nonneg b,sqrt_nonneg (a+b),mul_nonneg (sqrt_nonneg a) (sqrt_nonneg b)]
private theorem inside (u v t:ℝ) (hu:u∈Icc (0:ℝ) 1) (hv:v∈Icc (0:ℝ) 1) (ht:t∈Icc (0:ℝ) 1):
    mix u v t∈Icc (0:ℝ) 1:=by
  unfold mix
  constructor
  · exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) hu.1) (mul_nonneg ht.1 hv.1)
  · have H:=mul_le_mul_of_nonneg_left hu.2 (sub_nonneg.mpr ht.2)
    have K:=mul_le_mul_of_nonneg_left hv.2 ht.1
    linarith
private theorem interp {ι:Type*} (A B:ι→ℂ) (W:ℝ→ℝ)
    (hw:∀ t∈Icc (0:ℝ) 1,IsLUB (range (value A B t)) (W t))
    (u v t:ℝ) (hu:u∈Icc (0:ℝ) 1) (hv:v∈Icc (0:ℝ) 1) (ht:t∈Icc (0:ℝ) 1):
    W (mix u v t)≤sqrt (1-t)*W u+sqrt t*W v:=by
  apply (hw _ (inside u v t hu hv ht)).2
  rintro r ⟨i,rfl⟩
  have EU:0≤(1-u)*‖A i‖^2+u*‖B i‖^2:=add_nonneg
    (mul_nonneg (sub_nonneg.mpr hu.2) (sq_nonneg _)) (mul_nonneg hu.1 (sq_nonneg _))
  have EV:0≤(1-v)*‖A i‖^2+v*‖B i‖^2:=add_nonneg
    (mul_nonneg (sub_nonneg.mpr hv.2) (sq_nonneg _)) (mul_nonneg hv.1 (sq_nonneg _))
  have H:=sqrt_sum _ _ (mul_nonneg (sub_nonneg.mpr ht.2) EU) (mul_nonneg ht.1 EV)
  rw [sqrt_mul (sub_nonneg.mpr ht.2),sqrt_mul ht.1] at H
  have P:=add_le_add (mul_le_mul_of_nonneg_left ((hw u hu).1 ⟨i,rfl⟩) (sqrt_nonneg (1-t)))
    (mul_le_mul_of_nonneg_left ((hw v hv).1 ⟨i,rfl⟩) (sqrt_nonneg t))
  unfold value mix at *
  have E:(1-((1-t)*u+t*v))*‖A i‖^2+((1-t)*u+t*v)*‖B i‖^2=
    (1-t)*((1-u)*‖A i‖^2+u*‖B i‖^2)+t*((1-v)*‖A i‖^2+v*‖B i‖^2):=by ring
  rw [E]
  exact H.trans P
private theorem integral_sqrt01 : (∫ t in (0:ℝ)..1,sqrt t)=2/3:=by
  simp_rw [sqrt_eq_rpow]
  rw [integral_rpow (Or.inl (by norm_num : -1 < (1/2:ℝ)))]
  norm_num
theorem solution {ι:Type*} (A B:ι→ℂ) (W:ℝ→ℝ)
    (hw:∀ t∈Icc (0:ℝ) 1,IsLUB (range (value A B t)) (W t))
    (u v:ℝ) (hu:u∈Icc (0:ℝ) 1) (hv:v∈Icc (0:ℝ) 1)
    (hI:IntervalIntegrable (fun t=>W (mix u v t)) volume 0 1)
    (hJ:IntervalIntegrable (fun t=>W (mix u v (1-t))) volume 0 1):
    (∀ t∈Icc (0:ℝ) 1,W (mix u v t)≤sqrt (1-t)*W u+sqrt t*W v) ∧
    sqrt 2*W ((u+v)/2)≤W u+W v ∧
    sqrt 2/2*W ((u+v)/2)≤(∫ t in (0:ℝ)..1,W (mix u v t))∧
    (∫ t in (0:ℝ)..1,W (mix u v t))≤(2/3)*(W u+W v) :=by
  have F(t:ℝ) (ht:t∈Icc (0:ℝ) 1):W (mix u v t)≤sqrt (1-t)*W u+sqrt t*W v:=interp A B W hw u v t hu hv ht
  refine ⟨F,?_,?_,?_⟩
  · have H:=F (1/2) (by norm_num)
    have E:mix u v (1/2)=(u+v)/2:=by unfold mix;ring
    rw [E,show 1-1/2=(1/2:ℝ) by norm_num] at H
    have H2:sqrt (1/2:ℝ)*sqrt 2=1:=by rw [←sqrt_mul (by norm_num:0≤(1/2:ℝ))];norm_num
    have J:=mul_le_mul_of_nonneg_right H (sqrt_nonneg 2)
    nlinarith only [J,H2,show sqrt (1/2:ℝ)*W u*sqrt 2=W u by linear_combination W u*H2,
      show sqrt (1/2:ℝ)*W v*sqrt 2=W v by linear_combination W v*H2]
  · have P (t:ℝ) (ht:t∈Icc (0:ℝ) 1):sqrt 2*W ((u+v)/2)≤W (mix u v t)+W (mix u v (1-t)):=by
      have H:=interp A B W hw (mix u v t) (mix u v (1-t)) (1/2)
        (inside _ _ _ hu hv ht) (inside _ _ _ hu hv ⟨by linarith [ht.2],by linarith [ht.1]⟩) (by norm_num)
      have E:mix (mix u v t) (mix u v (1-t)) (1/2)=(u+v)/2:=by unfold mix;ring
      rw [E,show 1-1/2=(1/2:ℝ) by norm_num] at H
      have H2:sqrt (1/2:ℝ)*sqrt 2=1:=by rw [←sqrt_mul (by norm_num:0≤(1/2:ℝ))];norm_num
      have J:=mul_le_mul_of_nonneg_right H (sqrt_nonneg 2)
      nlinarith only [J,H2,show sqrt (1/2:ℝ)*W (mix u v t)*sqrt 2=W (mix u v t) by linear_combination W (mix u v t)*H2,
        show sqrt (1/2:ℝ)*W (mix u v (1-t))*sqrt 2=W (mix u v (1-t)) by linear_combination W (mix u v (1-t))*H2]
    have HI:=intervalIntegral.integral_mono_on (by norm_num:(0:ℝ)≤1)
      (_root_.intervalIntegrable_const (c:=sqrt 2*W ((u+v)/2))) (hI.add hJ) P
    rw [intervalIntegral.integral_add hI hJ] at HI
    have E:(∫ t in (0:ℝ)..1,W (mix u v (1-t)))=∫ t in (0:ℝ)..1,W (mix u v t):=by
      simpa using intervalIntegral.integral_comp_sub_left (a:=0) (b:=1) (fun t=>W (mix u v t)) 1
    rw [E] at HI
    norm_num at HI
    linarith
  · have hL:IntervalIntegrable (fun t:ℝ=>sqrt (1-t)*W u) volume 0 1:=(by fun_prop:Continuous (fun t:ℝ=>sqrt (1-t)*W u)).intervalIntegrable _ _
    have hR:IntervalIntegrable (fun t:ℝ=>sqrt t*W v) volume 0 1:=(by fun_prop:Continuous (fun t:ℝ=>sqrt t*W v)).intervalIntegrable _ _
    have HH:=intervalIntegral.integral_mono_on (by norm_num:(0:ℝ)≤1) hI (hL.add hR) F
    rw [intervalIntegral.integral_add hL hR,intervalIntegral.integral_mul_const,intervalIntegral.integral_mul_const] at HH
    have E:(∫ t in (0:ℝ)..1,sqrt (1-t))=2/3:=by
      rw [intervalIntegral.integral_comp_sub_left]
      norm_num
      exact integral_sqrt01
    rw [E,integral_sqrt01] at HH
    linarith
#print axioms solution
end LeanMathProofs.Range1101_1150.N1120

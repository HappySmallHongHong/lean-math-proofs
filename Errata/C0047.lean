import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/- Ren (2026), JMI 20, p1151 Corollary2.4. Nonnegative log f is
needed for the stated unnormalised exponential-gap chain. -/
namespace LeanMathProofs.Corrections.C0047
open Real

def Convex01 (g : ℝ → ℝ) : Prop :=
  ∀ x y t : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 → 0 ≤ t → t ≤ 1 →
    g ((1-t)*x+t*y) ≤ (1-t)*g x+t*g y

theorem gap_exp (z w x y : ℝ) (hwz : w ≤ z) (hzx : z ≤ x)
    (hgap : z-w ≤ x-y) : exp z-exp w ≤ exp x-exp y := by
  have h₁ : 0 ≤ 1-exp (w-z) := by
    rw [← exp_zero]; exact sub_nonneg.mpr (exp_le_exp.mpr (by linarith))
  have h₂ : 1-exp (w-z) ≤ 1-exp (y-x) := by
    linarith [exp_le_exp.mpr (show y-x ≤ w-z by linarith)]
  have he (a b : ℝ) : exp a-exp b = exp a * (1-exp (b-a)) := by
    rw [exp_sub]; field_simp [ne_of_gt (exp_pos a)]
  rw [he z w,he x y]
  exact mul_le_mul (exp_le_exp.mpr hzx) h₂ h₁ (exp_nonneg _)

/- midpoint and weighted Jensen gap bounds in the left half;
the upper bound uses the midpoint as a mixture of t and 1. -/
theorem left_gap (g : ℝ → ℝ) (hg : Convex01 g) (t : ℝ) (ht : 0≤t) (ht' : t≤1/2) :
    t*(g 0+g 1-2*g (1/2)) ≤ (1-t)*g 0+t*g 1-g t ∧
    (1-t)*g 0+t*g 1-g t ≤ (1-t)*(g 0+g 1-2*g (1/2)) := by
  have h₁ := hg 0 (1/2) (2*t) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by linarith) (by linarith)
  rw [show (1-2*t)*0+2*t*(1/2)=t by ring] at h₁
  have hd : 0 < 1-t := by linarith
  let u := (1/2-t)/(1-t)
  have hu : 0≤u := div_nonneg (by linarith) hd.le
  have hu' : u≤1 := (div_le_one hd).mpr (by linarith)
  have h₂ := hg t 1 u ht (by linarith) (by norm_num) (by norm_num) hu hu'
  have hmid : (1-u)*t+u*1=1/2 := by dsimp [u]; field_simp [ne_of_gt hd]; ring
  rw [hmid] at h₂
  have hmul := mul_le_mul_of_nonneg_left h₂ hd.le
  have hm : (1-t)*((1-u)*g t+u*g 1) = (1/2)*g t+(1/2-t)*g 1 := by
    dsimp [u];field_simp [ne_of_gt hd];ring
  rw [hm] at hmul
  exact ⟨by linarith,by linarith⟩

theorem gap_bounds (g : ℝ → ℝ) (hg : Convex01 g) (t : ℝ) (ht : 0≤t) (ht1 : t≤1) :
    min t (1-t)*(g 0+g 1-2*g (1/2)) ≤ (1-t)*g 0+t*g 1-g t ∧
    (1-t)*g 0+t*g 1-g t ≤ max t (1-t)*(g 0+g 1-2*g (1/2)) := by
  by_cases h : t≤1/2
  · rw [min_eq_left (by linarith),max_eq_right (by linarith)]
    exact left_gap g hg t ht h
  · let q : ℝ → ℝ := fun x=>g (1-x)
    have hq : Convex01 q := by
      intro x y u hx hx1 hy hy1 hu hu1
      have he := hg (1-x) (1-y) u (by linarith) (by linarith) (by linarith) (by linarith) hu hu1
      dsimp [q]
      rw [show 1-((1-u)*x+u*y)=(1-u)*(1-x)+u*(1-y) by ring]
      exact he
    have hh := left_gap q hq (1-t) (by linarith) (by linarith)
    dsimp [q] at hh
    norm_num at hh
    rw [min_eq_right (by linarith),max_eq_left (by linarith)]
    constructor <;> linarith [hh.1,hh.2]

theorem corrected_log_chain (g : ℝ → ℝ) (hg : Convex01 g)
    (hpos : ∀ x, 0≤x → x≤1 → 0≤g x) (t : ℝ) (ht : 0≤t) (ht1 : t≤1) :
    exp (min t (1-t)*(g 0+g 1))-exp (2*min t (1-t)*g (1/2))
        ≤ exp ((1-t)*g 0+t*g 1)-exp (g t) ∧
    exp ((1-t)*g 0+t*g 1)-exp (g t)
        ≤ exp (max t (1-t)*(g 0+g 1))-exp (2*max t (1-t)*g (1/2)) := by
  have g0 := hpos 0 (by norm_num) (by norm_num)
  have g1 := hpos 1 (by norm_num) (by norm_num)
  have mid := hg 0 1 (1/2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at mid
  have hv := hg 0 1 t (by norm_num) (by norm_num) (by norm_num) (by norm_num) ht ht1
  simp at hv
  have h := gap_bounds g hg t ht ht1
  have rm : 0≤min t (1-t) := le_min ht (by linarith)
  have r0 := min_le_left t (1-t)
  have r1 := min_le_right t (1-t)
  have R0 := le_max_left t (1-t)
  have R1 := le_max_right t (1-t)
  constructor
  · apply gap_exp
    · nlinarith [mul_nonneg rm (show 0≤g 0+g 1-2*g (1/2) by linarith)]
    · nlinarith [mul_nonneg g0 (sub_nonneg.mpr r1),mul_nonneg g1 (sub_nonneg.mpr r0)]
    · linarith [h.1]
  · apply gap_exp
    · exact hv
    · nlinarith [mul_nonneg g0 (sub_nonneg.mpr R1),mul_nonneg g1 (sub_nonneg.mpr R0)]
    · linarith [h.2]


theorem geometric_as_exp (a b r : ℝ) (ha : 0<a) (hb : 0<b) :
    (sqrt (b*a))^(2*r) = exp (r*(log a+log b)) := by
  rw [Real.sqrt_eq_rpow,←Real.rpow_mul (mul_nonneg hb.le ha.le),
    show (1/2:ℝ)*(2*r)=r by ring,Real.rpow_def_of_pos (mul_pos hb ha),Real.log_mul (ne_of_gt hb) (ne_of_gt ha)]
  congr 1
  ring

theorem power_as_exp (a r : ℝ) (ha : 0<a) : a^(2*r)=exp (2*r*log a) := by
  rw [Real.rpow_def_of_pos ha]
  congr 1
  ring

theorem mix_as_exp (a b t : ℝ) (ha : 0<a) (hb : 0<b) :
    a^(1-t)*b^t=exp ((1-t)*log a+t*log b) := by
  rw [Real.rpow_def_of_pos ha,Real.rpow_def_of_pos hb,←Real.exp_add]
  congr 1
  ring

theorem corrected_corollary (f : ℝ → ℝ) (hg : Convex01 (fun x=>log (f x)))
    (hf : ∀ x, 0≤x → x≤1 → 1≤f x) (t : ℝ) (ht : 0≤t) (ht1 : t≤1) :
    (sqrt (f 1*f 0))^(2*min t (1-t))-f (1/2)^(2*min t (1-t))
        ≤ f 0^(1-t)*f 1^t-f t ∧
    f 0^(1-t)*f 1^t-f t
        ≤ (sqrt (f 1*f 0))^(2*max t (1-t))-f (1/2)^(2*max t (1-t)) := by
  have hp (x : ℝ) (hx : 0≤x) (hx1 : x≤1) : 0<f x := lt_of_lt_of_le (by norm_num : (0:ℝ)<1) (hf x hx hx1)
  have h0 := hp 0 (by norm_num) (by norm_num)
  have h1 := hp 1 (by norm_num) (by norm_num)
  have hm := hp (1/2) (by norm_num) (by norm_num)
  have hlog := corrected_log_chain (fun x=>log (f x)) hg (fun x hx hx' => log_nonneg (hf x hx hx')) t ht ht1
  simpa only [← geometric_as_exp (f 0) (f 1) _ h0 h1,
    ← power_as_exp (f (1/2)) _ hm,← mix_as_exp (f 0) (f 1) _ h0 h1,Real.exp_log (hp t ht ht1)] using hlog

noncomputable def witnessLog (x : ℝ) : ℝ := log 2*(8*|x-1/2|-8)
noncomputable def witness (x : ℝ) : ℝ := exp (witnessLog x)

theorem witness_positive (x : ℝ) : 0<witness x := exp_pos _
theorem witness_log_convex : Convex01 (fun x=> log (witness x)) := by
  intro x y t hx hx1 hy hy1 ht ht1
  simp only [witness,log_exp,witnessLog]
  have h₀ : 0≤1-t := by linarith
  have h₁ : |(1-t)*x+t*y-1/2| ≤ (1-t)*|x-1/2|+t*|y-1/2| := by
    rw [show (1-t)*x+t*y-1/2=(1-t)*(x-1/2)+t*(y-1/2) by ring]
    simpa only [abs_mul,abs_of_nonneg h₀,abs_of_nonneg ht] using abs_add_le ((1-t)*(x-1/2)) (t*(y-1/2))
  have h₂ := mul_le_mul_of_nonneg_left h₁ (log_nonneg (by norm_num : (1:ℝ)≤2))
  linarith

theorem witness_values : witness 0=1/16 ∧ witness 1=1/16 ∧
    witness (1/2)=1/256 ∧ witness (1/4)=1/64 := by
  have he (n : ℕ) : exp (-(log 2*(n:ℝ))) = ((2:ℝ)^n)⁻¹ := by
    rw [exp_neg, mul_comm (log 2),exp_nat_mul,exp_log (by norm_num : (0:ℝ)<2)]
  have h4 := he 4
  have h8 := he 8
  have h6 := he 6
  norm_num at h4 h8 h6
  simp only [witness,witnessLog]
  norm_num [abs_of_nonpos,abs_of_nonneg,h4,h8,h6]

/- Exact source lower gap at t=1/4, r=1/4; use logs to
discharge real powers by exact positive identities. -/
theorem exact_lower_counterexample :
    (sqrt (witness 1*witness 0))^(1/2:ℝ)-witness (1/2)^(1/2:ℝ)
      > witness 0^(3/4:ℝ)*witness 1^(1/4:ℝ)-witness (1/4) := by
  obtain ⟨h0,h1,hm,hq⟩ := witness_values
  rw [h0,h1,hm,hq]
  rw [← Real.rpow_add (by norm_num : (0:ℝ)<1/16),show (3/4:ℝ)+1/4=1 by norm_num,Real.rpow_one]
  have ha : sqrt ((1/16:ℝ)*(1/16))=1/16 := by
    rw [← sq,Real.sqrt_sq (by norm_num : (0:ℝ)≤1/16)]
  rw [ha,← Real.sqrt_eq_rpow,← Real.sqrt_eq_rpow]
  have h16 : sqrt (1/16:ℝ)=1/4 := by rw [show (1/16:ℝ)=(1/4)^2 by norm_num,Real.sqrt_sq (by norm_num : (0:ℝ)≤1/4)]
  have h256 : sqrt (1/256:ℝ)=1/16 := by rw [show (1/256:ℝ)=(1/16)^2 by norm_num,Real.sqrt_sq (by norm_num : (0:ℝ)≤1/16)]
  rw [h16,h256]; norm_num

#print axioms gap_exp
#print axioms left_gap
#print axioms gap_bounds
#print axioms corrected_log_chain
#print axioms corrected_corollary
#print axioms witness_positive
#print axioms witness_log_convex
#print axioms witness_values
#print axioms exact_lower_counterexample
end LeanMathProofs.Corrections.C0047

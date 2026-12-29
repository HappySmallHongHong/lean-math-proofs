import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic
/- Senasukh–Saejung JMI17 (2023), Proposition 3.1 pp727–728,
 DOI 10.7153/jmi-2023-17-47. Exact Eq(1.5) p723. Both bounds. -/
namespace LeanMathProofs.Range1051_1100.N1081
variable {X Y:Type*} [AddCommGroup X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
def defect (f:X→Y) (x y z:X) := f (x+y+z)+f (x+y-z)-2 • f x-2 • f y-f z-f (-z)
theorem solution (f:X→Y) (φ:X→X→X→ℝ) (α β:ℂ) (hs:4*‖α‖+‖β‖<4)
    (hφ:φ 0 0 0=0)
    (H:∀ x y z,‖defect f x y z‖≤‖α • (f (x+y-z)+f (x-y+z)-2 • f x-f y-f (-y)-f z-f (-z))‖+
      ‖β • (f (x+y+z)-f (x+z)-f y)‖+φ x y z) :
    (∀ x, ‖f x+f (-x)‖≤min (φ x (-x) (-x)) (φ (-x) x x)/(2*(1-‖α‖)))∧
    (∀ x y, ‖f (x+y)+f (x-y)-2 • f x‖≤φ x 0 y/(1-‖α‖)+
      (1+‖α‖)/(2*(1-‖α‖)^2)*φ y (-y) (-y)) := by
  have ha:0<1-‖α‖:=by linarith [norm_nonneg β]
  have H0:=H 0 0 0
  simp only [defect,add_zero,sub_zero,neg_zero,norm_smul,hφ,add_zero] at H0
  rw [show f 0+f 0-2 • f 0-2 • f 0-f 0-f 0=-(4 • f 0) by abel,
    show f 0+f 0-2 • f 0-f 0-f 0-f 0-f 0=-(4 • f 0) by abel,
    show f 0-f 0-f 0=-f 0 by abel] at H0
  simp only [norm_neg,RCLike.norm_nsmul ℂ] at H0
  norm_num at H0
  have hzero:f 0=0:=by
    apply norm_eq_zero.mp
    by_contra! hn
    have P:=mul_pos (show 0<4-4*‖α‖-‖β‖ by linarith) (lt_of_le_of_ne (norm_nonneg (f 0)) (Ne.symm hn))
    nlinarith only [P,H0]
  have evenBound (x:X): ‖f x+f (-x)‖≤φ x (-x) (-x)/(2*(1-‖α‖)):=by
    have h:=H x (-x) (-x)
    simp only [defect,add_neg_cancel,zero_add,zero_sub,neg_neg,sub_neg_eq_add,
      add_sub_cancel_right,add_sub_cancel_left,add_neg_cancel_right,add_assoc,hzero,
      norm_smul,sub_zero,norm_zero,mul_zero,add_zero] at h
    have L:f (-x)+f x-2 • f x-2 • f (-x)-f (-x)-f x=-(2 • (f x+f (-x))) := by abel
    have R:f x+f x-2 • f x-f (-x)-f x-f (-x)-f x=-(2 • (f x+f (-x))) := by abel
    -- The two signed expressions agree; simplify their norms.
    rw [L,R] at h
    simp only [norm_neg,RCLike.norm_nsmul ℂ] at h
    norm_num at h
    apply (le_div_iff₀ (by positivity:0<2*(1-‖α‖))).mpr
    nlinarith only [h]
  constructor
  · intro x
    have h1:=evenBound x
    have h2:=evenBound (-x)
    rw [neg_neg,add_comm (f (-x)) (f x)] at h2
    rw [←min_div_div_right (by positivity:0≤2*(1-‖α‖))]
    exact le_min h1 h2
  · intro x y
    let A:=f (x+y)+f (x-y)-2 • f x
    let B:=f y+f (-y)
    have h:=H x 0 y
    simp only [defect,add_zero,sub_zero,neg_zero,hzero,nsmul_zero,sub_zero,sub_self,norm_smul,
      norm_zero,mul_zero,add_zero] at h
    have E1:f (x+y)+f (x-y)-2 • f x-f y-f (-y)=A-B:=by dsimp [A,B];abel
    have E2:f (x-y)+f (x+y)-2 • f x-f y-f (-y)=A-B:=by dsimp [A,B];abel
    rw [E1,E2] at h
    have D:‖A-B‖≤φ x 0 y/(1-‖α‖):=by
      apply (le_div_iff₀ ha).mpr
      nlinarith only [h]
    have T:=norm_add_le (A-B) B
    rw [sub_add_cancel] at T
    have HB:‖B‖≤φ y (-y) (-y)/(2*(1-‖α‖)):=evenBound y
    have Hφy:0≤φ y (-y) (-y):=by
      have P:=norm_nonneg B
      have Q:0≤φ y (-y) (-y)/(2*(1-‖α‖)):=P.trans HB
      have H:=mul_nonneg Q (by positivity : 0≤2*(1-‖α‖))
      rwa [div_mul_cancel₀ _ (by positivity : 0<2*(1-‖α‖)).ne'] at H
    have C:φ y (-y) (-y)/(2*(1-‖α‖))≤(1+‖α‖)/(2*(1-‖α‖)^2)*φ y (-y) (-y):=by
      rw [show φ y (-y) (-y)/(2*(1-‖α‖))=(1-‖α‖)/(2*(1-‖α‖)^2)*φ y (-y) (-y) by field_simp;ring]
      apply mul_le_mul_of_nonneg_right _ Hφy
      apply div_le_div_of_nonneg_right _ (by positivity)
      linarith [norm_nonneg α]
    change ‖A‖≤_
    linarith only [T,D,HB,C]
#print axioms solution
end LeanMathProofs.Range1051_1100.N1081

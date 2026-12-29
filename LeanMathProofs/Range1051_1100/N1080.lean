import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic
/- Senasukh–Saejung JMI17 (2023), Proposition 2.2 p725 Eq(2.3);
 DOI 10.7153/jmi-2023-17-47. Eq(1.4) p723.
 Abstract additive commutative input group suffices. -/
namespace LeanMathProofs.Range1051_1100.N1080
variable {X Y:Type*} [AddCommGroup X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
def defect (f:X→Y) (x y z:X) := f (x+y+z)+f (x+y-z)-2 • f x-2 • f y-f z-f (-z)
theorem solution (f:X→Y) (φ:X→X→X→ℝ) (α β:ℂ) (hs:‖α‖+‖β‖<2)
    (H:∀ x y z,‖defect f x y z‖≤‖α • (f (x+y+z)-f x-f y-f z)‖+
      ‖β • (f (x+y-z)-f x-f y-f (-z))‖+φ x y z) :
    ∀ x y,‖f (x+y)-f x-f y‖ ≤ φ x y 0/(2-‖α‖-‖β‖)+
      (2+‖α‖+‖β‖)/(2*(2-‖α‖-‖β‖)^2)*φ 0 0 0 := by
  have HD:0<2-‖α‖-‖β‖:=by linarith
  have H0:=H 0 0 0
  simp only [defect,add_zero,sub_zero,neg_zero,norm_smul] at H0
  rw [show f 0+f 0-2 • f 0-2 • f 0-f 0-f 0=-(4 • f 0) by abel,
    show f 0-f 0-f 0-f 0=-(2 • f 0) by abel] at H0
  simp only [norm_neg,RCLike.norm_nsmul ℂ] at H0
  norm_num at H0
  have B0:‖f 0‖ ≤ φ 0 0 0/(2*(2-‖α‖-‖β‖)):=by
    apply (le_div_iff₀ (by positivity:0<2*(2-‖α‖-‖β‖))).mpr
    nlinarith only [H0]
  intro x y
  let d:=f (x+y)-f x-f y
  let s:=2-‖α‖-‖β‖
  have h:=H x y 0
  simp only [defect,add_zero,sub_zero,neg_zero,norm_smul] at h
  have E:f (x+y)+f (x+y)-2 • f x-2 • f y-f 0-f 0=2 • (d-f 0):=by dsimp [d];abel
  rw [E] at h
  change ‖2 • (d-f 0)‖≤‖α‖*‖d-f 0‖+‖β‖*‖d-f 0‖+φ x y 0 at h
  simp only [RCLike.norm_nsmul ℂ] at h
  norm_num at h
  have D:‖d-f 0‖ ≤ φ x y 0/s:=by
    apply (le_div_iff₀ HD).mpr
    dsimp [s]
    nlinarith only [h]
  have DT:=norm_add_le (d-f 0) (f 0)
  rw [sub_add_cancel] at DT
  have B:‖d‖≤φ x y 0/s+φ 0 0 0/(2*s):=by linarith only [DT,D,B0]
  have C:φ 0 0 0/(2*s)≤(2+‖α‖+‖β‖)/(2*s^2)*φ 0 0 0:=by
    have HP:0≤φ 0 0 0:=by nlinarith only [H0, mul_nonneg HD.le (norm_nonneg (f 0))]
    have hs0:0<s:=HD
    have E:φ 0 0 0/(2*s)=s/(2*s^2)*φ 0 0 0:=by field_simp;ring
    rw [E]
    apply mul_le_mul_of_nonneg_right _ HP
    apply div_le_div_of_nonneg_right _ (by positivity)
    dsimp [s]
    linarith [norm_nonneg α,norm_nonneg β]
  exact B.trans (add_le_add_left C _)
#print axioms solution
end LeanMathProofs.Range1051_1100.N1080

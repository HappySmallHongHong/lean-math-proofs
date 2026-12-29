import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
/-! CMS COMC 2004 A7 exam p.3. Real powers, exact positive-domain classification.
https://cms.math.ca/wp-content/uploads/2024/06/comc2004-exam-en.pdf#page=3 -/
namespace LeanMathProofs.Range1151_1200.N1169
theorem solution (a b:ℝ) (ha:1<a) (hb:0<b) :
    (a*b=a^b ∧ a/b=a^(3*b)) ↔ a=4 ∧ b=1/2 := by
  have ha0:0<a := by linarith
  constructor
  · rintro ⟨h1,h2⟩
    have hlog:0<Real.log a := Real.log_pos ha
    have h1' := congrArg Real.log h1
    have h2' := congrArg Real.log h2
    rw [Real.log_mul ha0.ne' hb.ne',Real.log_rpow ha0] at h1'
    rw [Real.log_div ha0.ne' hb.ne',Real.log_rpow ha0] at h2'
    have hprod:(4*b-2)*Real.log a=0 := by nlinarith
    have hzero:4*b-2=0 := (mul_eq_zero.mp hprod).resolve_right hlog.ne'
    have hb' : b=1/2 := by linarith
    rw [hb', ← Real.sqrt_eq_rpow] at h1
    have hs:=Real.sq_sqrt ha0.le
    have hsq : a^2=4*a := by nlinarith [congrArg (fun x:ℝ=>x^2) h1]
    have hfac:a*(a-4)=0:=by nlinarith
    have he: a-4=0 := (mul_eq_zero.mp hfac).resolve_left ha0.ne'
    exact ⟨by linarith,hb'⟩
  · rintro ⟨rfl,rfl⟩
    constructor
    · rw [← Real.sqrt_eq_rpow];norm_num
    · rw [show 3*(1/2:ℝ)=1+1/2 by norm_num,Real.rpow_add (by norm_num), Real.rpow_one,← Real.sqrt_eq_rpow];norm_num
#print axioms solution
end LeanMathProofs.Range1151_1200.N1169

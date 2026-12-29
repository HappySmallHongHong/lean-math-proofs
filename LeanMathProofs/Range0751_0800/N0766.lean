import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic
namespace LeanMathProofs.Range0751_0800.N0766
noncomputable def logb (b x : ℝ) := Real.log x/Real.log b
theorem solution (x : ℝ) :
    (0<5*x+9 ∧ 5*x+9≠1 ∧ 0<x+3 ∧ x+3≠1 ∧
     logb (5*x+9) (x^2+6*x+9) + logb (x+3) (5*x^2+24*x+27)=4) ↔
     x= -3/2 ∨ x=0 ∨ x= -1 := by
  constructor
  · rintro ⟨ha,ha1,hb,hb1,h⟩
    have hLa : Real.log (5*x+9)≠0 := Real.log_ne_zero.mpr ⟨ne_of_gt ha,ha1,by linarith⟩
    have hLb : Real.log (x+3)≠0 := Real.log_ne_zero.mpr ⟨ne_of_gt hb,hb1,by linarith⟩
    unfold logb at h
    rw [show x^2+6*x+9=(x+3)^2 by ring,show 5*x^2+24*x+27=(x+3)*(5*x+9) by ring,
      Real.log_pow,Real.log_mul hb.ne' ha.ne'] at h
    push_cast at h
    field_simp [hLa,hLb] at h
    let u := Real.log (x+3)
    let v := Real.log (5*x+9)
    have hfac : (u-v)*(2*u-v)=0 := by dsimp [u,v]; nlinarith only [h]
    rcases mul_eq_zero.mp hfac with hh|hh
    · have he : u=v := sub_eq_zero.mp hh
      have he' := congrArg Real.exp he
      dsimp [u,v] at he'
      rw [Real.exp_log hb,Real.exp_log ha] at he'
      left; linarith
    · have he : 2*u=v := sub_eq_zero.mp hh
      have he' : Real.log ((x+3)^2)=Real.log (5*x+9) := by
        rw [Real.log_pow]
        simpa [u,v] using he
      have he'' := congrArg Real.exp he'
      rw [Real.exp_log (by positivity),Real.exp_log ha] at he''
      have hm : x*(x+1)=0 := by nlinarith only [he'']
      rcases mul_eq_zero.mp hm with hm|hm
      · right; left; exact hm
      · right; right; linarith
  · rintro (rfl|rfl|rfl)
    · refine ⟨by norm_num,by norm_num,by norm_num,by norm_num,?_⟩
      have hL : Real.log (3/2:ℝ)≠0 := ne_of_gt (Real.log_pos (by norm_num))
      unfold logb
      norm_num
      rw [show (9/4:ℝ)=(3/2)^2 by norm_num, Real.log_pow]
      push_cast
      field_simp [hL]
      ring
    · refine ⟨by norm_num,by norm_num,by norm_num,by norm_num,?_⟩
      have hL : Real.log (3:ℝ)≠0 := ne_of_gt (Real.log_pos (by norm_num))
      unfold logb
      norm_num
      rw [show (27:ℝ)=3^3 by norm_num,Real.log_pow]
      push_cast
      field_simp [hL]
      ring
    · refine ⟨by norm_num,by norm_num,by norm_num,by norm_num,?_⟩
      have hL : Real.log (2:ℝ)≠0 := ne_of_gt (Real.log_pos (by norm_num))
      unfold logb
      norm_num
      rw [show (8:ℝ)=2^3 by norm_num,Real.log_pow]
      push_cast
      field_simp [hL]
      ring
#print axioms solution
end LeanMathProofs.Range0751_0800.N0766

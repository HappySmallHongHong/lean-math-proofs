import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic
namespace LeanMathProofs.Range0451_0500.N0454
noncomputable def phi : ℝ := (1+Real.sqrt 5)/2
def admissible (r : ℝ) : Prop :=
    ∃ a b c d : ℝ, 0<a∧0<b∧0<c∧0<d∧a≠b∧
      b=r*a∧c=r*b∧d=r*c∧1/a+1/d=2/b
theorem solution (r : ℝ) : admissible r ↔ r=phi := by
  have hs : (Real.sqrt 5)^2=5 := Real.sq_sqrt (by norm_num)
  have hs0 : 0≤Real.sqrt 5 := Real.sqrt_nonneg _
  constructor
  · rintro ⟨a,b,c,d,ha,hb,hc,hd,hne,h1,h2,h3,h4⟩
    have hr : 0<r := by
      by_contra hh
      have hh' := mul_nonpos_of_nonpos_of_nonneg (show r≤0 by linarith) (show 0≤a by linarith)
      linarith
    have hr1 : r≠1 := by intro hh; rw [hh,one_mul] at h1; exact hne h1.symm
    rw [h1] at h2
    rw [h2] at h3
    rw [h1,h3] at h4
    field_simp at h4
    have hpoly : r^3-2*r^2+1=0 := by
      have hprod : a^2*r*(r^3-2*r^2+1)=0 := by
        nlinarith only [h4]
      have hne' : a^2*r≠0 := by positivity
      exact (mul_eq_zero.mp hprod).resolve_left hne'
    have he : (r-1)*(r^2-r-1)=0 := by nlinarith only [hpoly]
    have hq : r^2-r-1=0 := (mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr hr1)
    have he' : (2*r-1-Real.sqrt 5)*(2*r-1+Real.sqrt 5)=0 := by nlinarith only [hq,hs]
    rcases mul_eq_zero.mp he' with he'|he'
    · unfold phi; linarith
    · have hs1 : 1<Real.sqrt 5 := by nlinarith only [hs,hs0]
      linarith
  · rintro rfl
    have hp : 1<phi := by
      unfold phi
      have hs1 : 1<Real.sqrt 5 := by nlinarith only [hs,hs0]
      linarith
    have hpq : phi^2-phi-1=0 := by unfold phi; nlinarith only [hs]
    have hp3 : phi^3-2*phi^2+1=0 := by
      have he := congrArg (fun x : ℝ => (phi-1)*x) hpq
      simp only at he
      nlinarith only [he]
    refine ⟨1,phi,phi^2,phi^3,by norm_num,by linarith,by positivity,by positivity,
      by linarith,by ring,by ring,by ring,?_⟩
    field_simp
    linear_combination phi*hp3
#print axioms solution
end LeanMathProofs.Range0451_0500.N0454

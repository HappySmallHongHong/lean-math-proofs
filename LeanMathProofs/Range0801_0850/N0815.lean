import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
/-! COMC 2017 B4, CMS official p.9.
https://cms.math.ca/wp-content/uploads/2024/06/comc2017-official-solutions-en.pdf#page=9 -/
namespace LeanMathProofs.Range0801_0850.N0815
def Feasible (a : ℕ) : Prop :=
  0<a ∧ ∃ b c : ℕ, a<b ∧ b<c ∧ b+b=a+c ∧
  ∃ r s : ℝ, r≠s ∧ (a:ℝ)*r^2+b*r+c=s ∧ (a:ℝ)*s^2+b*s+c=r ∧ r*s=2017
theorem lower (a : ℕ) (h : Feasible a) : 9≤a := by
  rcases h with ⟨ha,b,c,hab,hbc,hap,r,s,hrs,hr,hs,hprod⟩
  have e : (r-s)*((a:ℝ)*(r+s)+b+1)=0 := by nlinarith only [hr,hs]
  have e' := (mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr hrs)
  have eq1 : (a:ℝ)*(r+s)= -((b:ℝ)+1) := by linarith
  have eq2 : (a:ℝ)*2017 = (c:ℝ)-(r+s) := by
    have he : (a:ℝ)*r^2+b*r+c-s=0 := by linarith
    have h3 : ((a:ℝ)*(r+s)+b+1)*r=0 := by rw [e']; ring
    have h4 : (a:ℝ)*(r*s)=(a:ℝ)*2017 := by rw [hprod]
    nlinarith only [he,h3,h4]
  have eq3 : (a:ℝ)^2*2017 = (a:ℝ)*c+b+1 := by
    have he := congrArg (fun x : ℝ => (a:ℝ)*x) eq2
    dsimp at he
    nlinarith only [he,eq1]
  have hnat : a^2*2017=a*c+b+1 := by exact_mod_cast eq3
  by_contra! hn
  have ha8 : a≤8 := by omega
  interval_cases a <;> omega
theorem attained : Feasible 9 := by
  refine ⟨by decide,8603,17197,by decide,by decide,by decide,
    -478+3*Real.sqrt 25163,-478-3*Real.sqrt 25163,?_ ,?_ ,?_ ,?_⟩
  · have hh : 0<Real.sqrt (25163:ℝ) := by positivity
    linarith
  · have he := Real.sq_sqrt (show (0:ℝ)≤25163 by norm_num)
    push_cast
    nlinarith only [he]
  · have he := Real.sq_sqrt (show (0:ℝ)≤25163 by norm_num)
    push_cast
    nlinarith only [he]
  · have he := Real.sq_sqrt (show (0:ℝ)≤25163 by norm_num)
    nlinarith
#print axioms lower
#print axioms attained
end LeanMathProofs.Range0801_0850.N0815

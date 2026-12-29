import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
/-! Source: https://cemc.uwaterloo.ca/sites/default/files/documents/2021/2021FermatContest.html
Q18. Isosceles triangle equal sides s, base b. Semicircle area πd²/8
for diameter d. Dropping the median altitude gives base-angle cosine
c=b/(2s). The three semicircles total five times the base semicircle. -/
namespace LeanMathProofs.Range0551_0600.N0595
noncomputable def semi (d : ℝ) : ℝ := Real.pi*d^2/8
theorem cosine (s b c : ℝ) (hs : 0<s) (hb : 0<b)
    (ha : semi s+semi s+semi b=5*semi b) (hc : 2*s*c=b) :
    c=1/Real.sqrt 8 := by
  unfold semi at ha
  have hz : Real.pi*(s^2-2*b^2)=0 := by nlinarith
  have hsq : s^2=2*b^2 := by
    rcases mul_eq_zero.mp hz with h|h
    · exact False.elim ((ne_of_gt Real.pi_pos) h)
    · linarith
  have hs2 : (Real.sqrt 2)^2=2 := Real.sq_sqrt (by norm_num)
  have hp2 : 0<Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hh : (Real.sqrt 2*b)^2=2*b^2 := by
    nlinarith [congrArg (fun x : ℝ => x*b^2) hs2]
  have hfact : (s-Real.sqrt 2*b)*(s+Real.sqrt 2*b)=0 := by nlinarith
  have he : s=Real.sqrt 2*b := by
    rcases mul_eq_zero.mp hfact with h|h
    · linarith
    · have hp : 0<Real.sqrt 2*b := mul_pos hp2 hb
      linarith
  have h8 : Real.sqrt 8=2*Real.sqrt 2 := by
    have hsq8 : (Real.sqrt 8)^2=8 := Real.sq_sqrt (by norm_num)
    have hf : (Real.sqrt 8-2*Real.sqrt 2)*(Real.sqrt 8+2*Real.sqrt 2)=0 := by nlinarith
    rcases mul_eq_zero.mp hf with H|H
    · linarith
    · linarith [Real.sqrt_nonneg (8:ℝ)]
  rw [he] at hc
  have hmul : b*(2*Real.sqrt 2*c-1)=0 := by nlinarith
  have hc' : 2*Real.sqrt 2*c=1 := by
    rcases mul_eq_zero.mp hmul with H|H
    · exact False.elim ((ne_of_gt hb) H)
    · linarith
  apply (eq_div_iff (ne_of_gt (Real.sqrt_pos.2 (by norm_num)))).2
  rw [h8]
  nlinarith
#print axioms cosine
end LeanMathProofs.Range0551_0600.N0595
